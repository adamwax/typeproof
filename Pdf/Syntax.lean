import Pdf.Object

/-! Reading PDF's object syntax. Each reader takes the position to start at and returns the position
after what it read. -/

namespace Pdf.Syntax

@[inline] def isSpace (byte : UInt8) : Bool :=
  byte == 32 || byte == 10 || byte == 13 || byte == 9 || byte == 12 || byte == 0

@[inline] def isDelimiter (byte : UInt8) : Bool :=
  byte == '('.toUInt8 || byte == ')'.toUInt8 || byte == '<'.toUInt8 || byte == '>'.toUInt8
    || byte == '['.toUInt8 || byte == ']'.toUInt8 || byte == '{'.toUInt8 || byte == '}'.toUInt8
    || byte == '/'.toUInt8 || byte == '%'.toUInt8

@[inline] def isRegular (byte : UInt8) : Bool :=
  !isSpace byte && !isDelimiter byte

@[inline] def isDigit (byte : UInt8) : Bool :=
  '0'.toUInt8 ≤ byte && byte ≤ '9'.toUInt8

def hexValue? (byte : UInt8) : Option UInt8 :=
  if isDigit byte then some (byte - '0'.toUInt8)
  else if 'a'.toUInt8 ≤ byte && byte ≤ 'f'.toUInt8 then some (byte - 'a'.toUInt8 + 10)
  else if 'A'.toUInt8 ≤ byte && byte ≤ 'F'.toUInt8 then some (byte - 'A'.toUInt8 + 10)
  else none

/-- The byte at `position`, or 0 past the end. -/
@[inline] def byteAt (data : ByteArray) (position : Nat) : UInt8 :=
  if h : position < data.size then data[position] else 0

/-- The first position from `position` on whose byte fails `accept`. -/
@[specialize] def skipWhile (accept : UInt8 → Bool) (data : ByteArray) (position : Nat) : Nat :=
  if h : position < data.size then
    if accept data[position] then skipWhile accept data (position + 1) else position
  else position
termination_by data.size - position

/-- Skips white space and comments. -/
def skipSpace (data : ByteArray) (position : Nat) : Nat :=
  if h : position < data.size then
    let byte := data[position]
    if isSpace byte then skipSpace data (position + 1)
    else if byte == '%'.toUInt8 then
      let stop := skipWhile (fun byte => byte != 10 && byte != 13) data (position + 1)
      if position < stop then skipSpace data stop else position
    else position
  else position
termination_by data.size - position

theorem le_skipSpace (data : ByteArray) (position : Nat) : position ≤ skipSpace data position := by
  fun_induction skipSpace <;> omega

def startsWith (data : ByteArray) (position : Nat) (word : String) : Bool :=
  let bytes := word.toUTF8
  position + bytes.size ≤ data.size && go bytes 0
where
  go (bytes : ByteArray) (index : Nat) : Bool :=
    if h : index < bytes.size then
      byteAt data (position + index) == bytes[index] && go bytes (index + 1)
    else true
  termination_by bytes.size - index

/-- Whether the word at `position` is exactly `word`. -/
def isWord (data : ByteArray) (position : Nat) (word : String) : Bool :=
  startsWith data position word
    && (position + word.utf8ByteSize ≥ data.size || !isRegular (byteAt data (position + word.utf8ByteSize)))

/-- How many digits of a number count. Nobody means more, and they would be slow to work with. -/
def mostDigits : Nat := 40

/-- Reads digits, returning the number that the first `most` of them extend `value` to. -/
def digits (data : ByteArray) (position value : Nat) (most : Nat := mostDigits) : Nat × Nat :=
  if h : position < data.size then
    let byte := data[position]
    if isDigit byte then
      match most with
      | 0 => digits data (position + 1) value 0
      | most + 1 => digits data (position + 1) (value * 10 + (byte - '0'.toUInt8).toNat) most
    else (value, position)
  else (value, position)
termination_by data.size - position

def natural? (data : ByteArray) (position : Nat) : Option (Nat × Nat) :=
  if isDigit (byteAt data position) then some (digits data position 0) else none

/-- Reads the power of ten at the end of a number like `1e-5`, which some programs write though PDF has no such numbers. -/
def power? (data : ByteArray) (position : Nat) : Option (Int × Nat) :=
  let letter := byteAt data position
  if letter != 'e'.toUInt8 && letter != 'E'.toUInt8 then none
  else
    let sign := byteAt data (position + 1)
    let start := if sign == '+'.toUInt8 || sign == '-'.toUInt8 then position + 2 else position + 1
    (natural? data start).map fun (power, next) =>
      let power : Int := min power mostDigits
      (if sign == '-'.toUInt8 then -power else power, next)

/-- Reads a number, forgiving repeated signs as other readers do. -/
def number? (data : ByteArray) (position : Nat) : Option (Object × Nat) :=
  let start := skipWhile (fun byte => byte == '+'.toUInt8 || byte == '-'.toUInt8) data position
  let isNegative := byteAt data position == '-'.toUInt8
  let signed (magnitude : Nat) : Int := if isNegative then -magnitude else magnitude
  let scaled (number : Decimal) (next : Nat) : Option (Decimal × Nat) := (power? data next).map fun (power, next) =>
    ({ mantissa := number.mantissa * 10 ^ power.toNat, places := number.places + (-power).toNat }, next)
  let (whole, stop) := digits data start 0
  if byteAt data stop == '.'.toUInt8 then
    let (mantissa, next) := digits data (stop + 1) whole
    let places := min mostDigits (next - (stop + 1))
    if stop == start && places == 0 then none
    else
      let number : Decimal := { mantissa := signed mantissa, places }
      let (number, next) := (scaled number next).getD (number, next)
      some (.real number, next)
  else if stop == start then none
  else match scaled { mantissa := signed whole, places := 0 } stop with
    | some (number, next) => some (.real number, next)
    | none => some (.int (signed whole), stop)

def latin1 (bytes : ByteArray) : String :=
  bytes.foldl (init := "") fun text byte => text.push (.ofNat byte.toNat)

/-- Puts the byte in its place that two hexadecimal digits after a mark stand for. -/
def unescape (mark : UInt8) (bytes : ByteArray) : ByteArray :=
  go 0 (.emptyWithCapacity bytes.size)
where
  go (index : Nat) (out : ByteArray) : ByteArray :=
    if h : index < bytes.size then
      let byte := bytes[index]
      if byte != mark then go (index + 1) (out.push byte)
      else match hexValue? (byteAt bytes (index + 1)), hexValue? (byteAt bytes (index + 2)) with
        | some high, some low => go (index + 3) (out.push (high <<< 4 ||| low))
        | _, _ => go (index + 1) (out.push byte)
    else out
  termination_by bytes.size - index

/-- Reads a name from the byte after its slash. -/
def name (data : ByteArray) (position : Nat) : String × Nat :=
  let stop := skipWhile isRegular data position
  let bytes := data.extract position stop
  let mark := '#'.toUInt8
  (latin1 (if bytes.data.contains mark then unescape mark bytes else bytes), stop)

/-- Reads a string from the byte after its opening parenthesis. -/
def literalString (data : ByteArray) (position : Nat) (nesting : Nat := 0) (out : ByteArray := .empty) :
    ByteArray × Nat :=
  if h : position < data.size then
    let byte := data[position]
    let next := position + 1
    if byte == '('.toUInt8 then literalString data next (nesting + 1) (out.push byte)
    else if byte == ')'.toUInt8 then
      if nesting == 0 then (out, next) else literalString data next (nesting - 1) (out.push byte)
    else if byte == 13 then
      literalString data (if byteAt data next == 10 then next + 1 else next) nesting (out.push 10)
    else if byte == '\\'.toUInt8 then
      let escaped := byteAt data next
      let next := next + 1
      match Char.ofNat escaped.toNat with
      | 'n' => literalString data next nesting (out.push 10)
      | 'r' => literalString data next nesting (out.push 13)
      | 't' => literalString data next nesting (out.push 9)
      | 'b' => literalString data next nesting (out.push 8)
      | 'f' => literalString data next nesting (out.push 12)
      | '\n' => literalString data next nesting out
      | '\r' => literalString data (if byteAt data next == 10 then next + 1 else next) nesting out
      | _ =>
        let isOctal (byte : UInt8) := '0'.toUInt8 ≤ byte && byte ≤ '7'.toUInt8
        if isOctal escaped then
          let second := byteAt data next
          let third := byteAt data (next + 1)
          let value := escaped - '0'.toUInt8
          if isOctal second then
            let value := value * 8 + (second - '0'.toUInt8)
            if isOctal third then
              literalString data (next + 2) nesting (out.push (value * 8 + (third - '0'.toUInt8)))
            else literalString data (next + 1) nesting (out.push value)
          else literalString data next nesting (out.push value)
        else literalString data next nesting (out.push escaped)
    else literalString data next nesting (out.push byte)
  else (out, position)
termination_by data.size - position
decreasing_by all_goals (try split) <;> omega

/-- Reads a hexadecimal string from the byte after its opening bracket. -/
def hexString (data : ByteArray) (position : Nat) (high : Option UInt8 := none)
    (out : ByteArray := .empty) : ByteArray × Nat :=
  if h : position < data.size then
    let byte := data[position]
    if byte == '>'.toUInt8 then (high.elim out fun high => out.push (high <<< 4), position + 1)
    else
      match hexValue? byte, high with
      | some digit, some high => hexString data (position + 1) none (out.push (high <<< 4 ||| digit))
      | some digit, none => hexString data (position + 1) (some digit) out
      | none, _ => hexString data (position + 1) high out
  else (out, position)
termination_by data.size - position

def deepest : Nat := 100

/-- The position after a word or bracket that no object starts with, if there is one. Damaged files have them. -/
def stray? (data : ByteArray) (start : Nat) : Option Nat :=
  let byte := byteAt data start
  if isRegular byte then some (skipWhile isRegular data start)
  else if [')', '>', ']', '{', '}'].any (·.toUInt8 == byte) then some (start + 1)
  else none

/-- Whether something follows that ends every array and dictionary, even those that nobody has closed. -/
def endsAll (data : ByteArray) (start : Nat) : Bool :=
  startsWith data start ">>" || ["endobj", "stream", "endstream"].any (isWord data start)

/-- Reads items until a closing bracket. What cannot be read counts as null. -/
def items (item : Nat → Except String (Object × Nat)) (data : ByteArray) (position : Nat)
    (found : Array Object) : Except String (Array Object × Nat) := do
  let start := skipSpace data position
  if start < data.size then
    if byteAt data start == ']'.toUInt8 then return (found, start + 1)
    let (value, next) ← match item start, stray? data start with
      | .error _, some next => if endsAll data start then return (found, start) else pure (.null, next)
      | read, _ => read
    if start < next then items item data next (found.push value)
    else throw s!"an array that cannot be read at byte {start}"
  else throw "an array that never ends"
termination_by data.size - position
decreasing_by have := le_skipSpace data position; omega

/-- Reads keys and values until `>>`. A key without a value is dropped, and so is what stands in the place of a key. -/
def entries (item : Nat → Except String (Object × Nat)) (data : ByteArray) (position : Nat)
    (found : Array (String × Object)) : Except String (Dict × Nat) := do
  let start := skipSpace data position
  if start < data.size then
    if startsWith data start ">>" then return (⟨found⟩, start + 2)
    let (next, found) ← if byteAt data start == '/'.toUInt8 then
        let (key, next) := name data (start + 1)
        let next := skipSpace data next
        if startsWith data next ">>" then return (⟨found⟩, next + 2)
        match item next, stray? data next with
        | .error _, some _ => pure (next, found)
        | read, _ => read.map fun (value, next) => (next, found.push (key, value))
      else if endsAll data start then return (⟨found⟩, start)
      else match stray? data start with
        | some next => pure (next, found)
        | none => (item start).map fun (_, next) => (next, found)
    if start < next then entries item data next found
    else throw s!"a dictionary that cannot be read at byte {start}"
  else throw "a dictionary that never ends"
termination_by data.size - position
decreasing_by have := le_skipSpace data position; omega

/-- Reads one object. A stream is read as its dictionary, stopping before `stream`. -/
def object (data : ByteArray) (position : Nat) (depth : Nat := deepest) :
    Except String (Object × Nat) := do
  match depth with
  | 0 => throw s!"objects nested too deeply at byte {position}"
  | depth + 1 =>
    let start := skipSpace data position
    if data.size ≤ start then throw "the data ends early"
    let byte := byteAt data start
    if isDigit byte then
      if let some (first, next) := natural? data start then
        if isSpace (byteAt data next) then
          if let some (second, next) := natural? data (skipSpace data next) then
            let next := skipSpace data next
            if isWord data next "R" then return (.ref first second, next + 1)
    if byte == '/'.toUInt8 then
      let (text, next) := name data (start + 1)
      return (.name text, next)
    else if byte == '('.toUInt8 then
      let (bytes, next) := literalString data (start + 1)
      return (.string bytes, next)
    else if byte == '['.toUInt8 then
      let (found, next) ← items (object data · depth) data (start + 1) #[]
      return (.array found, next)
    else if startsWith data start "<<" then
      let (found, next) ← entries (object data · depth) data (start + 2) #[]
      return (.dict found, next)
    else if byte == '<'.toUInt8 then
      let (bytes, next) := hexString data (start + 1)
      return (.string bytes, next)
    else if let some (value, next) := number? data start then return (value, next)
    else if isWord data start "true" then return (.bool true, start + 4)
    else if isWord data start "false" then return (.bool false, start + 5)
    else if isWord data start "null" then return (.null, start + 4)
    else throw s!"something that is not an object at byte {start}"

end Pdf.Syntax
