import Pdf.Syntax

/-! What a content stream is made of: operators, each of them after its operands. A page can have a million, so nothing here makes an object
for a number or for the name of an operator. -/

namespace Pdf

namespace Syntax

/-- Whether a number can start with this. -/
@[inline] def startsNumber (byte : UInt8) : Bool :=
  isDigit byte || byte == '-'.toUInt8 || byte == '.'.toUInt8 || byte == '+'.toUInt8

/-- Where the number at `position` ends that `number?` would read, or `position` itself if there is none. -/
def numberEnd (data : ByteArray) (position : Nat) : Nat :=
  let start := skipWhile (fun byte => byte == '+'.toUInt8 || byte == '-'.toUInt8) data position
  let stop := skipWhile isDigit data start
  let next := if byteAt data stop == '.'.toUInt8 then skipWhile isDigit data (stop + 1) else stop
  if stop == start && next ≤ stop + 1 then position
  else if isRegular (byteAt data next) then (power? data next).elim next (·.2)
  else next

/-- The number from `start` to `stop`, which `numberEnd` has found. -/
def float (data : ByteArray) (start stop : Nat) : Float :=
  -- So many digits fit into 64 bits.
  if stop - start ≤ 19 then go start 0 0 else exact ()
where
  exact (_ : Unit) : Float := ((number? data start).bind (·.1.toFloat?)).getD 0
  go (position : Nat) (mantissa : UInt64) (places : Nat) : Float :=
    if h : position < data.size ∧ position < stop then
      let byte := data[position]
      if isDigit byte then go (position + 1) (mantissa * 10 + (byte - '0'.toUInt8).toUInt64) places
      else if byte == '.'.toUInt8 then go (position + 1) mantissa (stop - (position + 1))
      else if startsNumber byte then go (position + 1) mantissa places
      else exact ()
    -- Below this, which is 2 ^ 53, a `Float` has every whole number.
    else if h : mantissa < 0x20000000000000 ∧ places < Decimal.powersOfTen.size then
      let value := mantissa.toFloat / Decimal.powersOfTen[places]
      if mantissa != 0 && byteAt data start == '-'.toUInt8 then -value else value
    else exact ()
  termination_by data.size - position

/-- The letters of an operator as one number, or 0 for a word that is longer than any of them. -/
def operator (data : ByteArray) (start stop : Nat) : UInt32 :=
  let letter (index : Nat) : UInt32 := if start + index < stop then (byteAt data (start + index)).toUInt32 else 0
  if start + 3 < stop then 0 else letter 0 ||| letter 1 <<< 8 ||| letter 2 <<< 16

/-- What `operator` gives for some letters, so that they can stand in a pattern. -/
scoped macro "letters! " word:str : term =>
  return Lean.Syntax.mkNatLit (word.getString.foldr (fun letter value => value * 256 + letter.toNat) 0)

end Syntax

/-- The operands of an operator. -/
structure Operands where
  count : Nat := 0
  /-- Each operand as a number, which is 0 for one that is something else. After the last there are old ones, whose places are used again. -/
  numbers : FloatArray := .empty
  /-- Those that are something else, with their places. -/
  others : Array (Nat × Object) := #[]
deriving Inhabited

namespace Operands

def add (operands : Operands) (value : Float) : Operands :=
  let { count, numbers, others } := operands
  { count := count + 1, others, numbers := if count < numbers.size then numbers.set! count value else numbers.push value }

def addOther (operands : Operands) (value : Object) : Operands :=
  let { count, others, .. } := operands
  { operands.add 0 with others := others.push (count, value) }

def clear (operands : Operands) : Operands := { operands with count := 0, others := #[] }

@[inline] def number (operands : Operands) (index : Nat) : Float :=
  if index < operands.count then operands.numbers.get! index else 0

/-- An operand that is no number. -/
def other (operands : Operands) (index : Nat) : Object :=
  (operands.others.find? (·.1 == index)).elim .null (·.2)

def last (operands : Operands) : Object := operands.other (operands.count - 1)

def name (operands : Operands) (index : Nat) : String := (operands.other index).toName?.getD ""

def string (operands : Operands) (index : Nat) : ByteArray := (operands.other index).toBytes?.getD .empty

/-- Only the numbers. -/
def values (operands : Operands) : Array Float :=
  let { count, others, .. } := operands
  let all := (Array.range count).map operands.number
  if others.isEmpty then all else (all.zipIdx.filter fun (_, index) => !others.any (·.1 == index)).map (·.1)

end Operands

end Pdf
