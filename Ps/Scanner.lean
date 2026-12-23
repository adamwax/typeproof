import Pdf.Filter
import Ps.Value

/-! Cutting the text of a PostScript program into tokens. -/

namespace Ps

open Pdf.Syntax (byteAt isRegular isDigit skipWhile hexValue?)

inductive Token where
  /-- Nothing but white space and comments was left. -/
  | done
  | number (value : Value)
  /-- A name after a slash, which stands for itself, by where its letters are. -/
  | literal (start stop : Nat)
  /-- A name after two slashes, whose value takes its place at once. -/
  | immediate (start stop : Nat)
  /-- A name to look up and run, brackets among them. -/
  | word (start stop : Nat)
  | string (bytes : ByteArray)
  | openBrace
  | closeBrace
  /-- Text that breaks off in the middle of a string, or a character that starts nothing. -/
  | damaged
deriving Inhabited

namespace Scanner

/-- Powers of ten that are exact in double precision. -/
def powersOfTen : FloatArray := Pdf.Decimal.powersOfTen

@[inline] def scaled (mantissa : UInt64) (exponent : Int) : Float :=
  if exponent == 0 then mantissa.toFloat
  else if -22 ≤ exponent && exponent < 0 then mantissa.toFloat / powersOfTen.get! exponent.natAbs
  else if 0 < exponent && exponent ≤ 22 then mantissa.toFloat * powersOfTen.get! exponent.toNat
  else if exponent > 400 then 1 / 0
  else if exponent < -400 then 0
  else mantissa.toFloat * (10 : Float).pow (.ofInt exponent)

/-- What digits add up to. Those that no longer fit are counted in `dropped`. -/
structure Digits where
  value : UInt64
  dropped : Nat
  next : Nat

def digits (data : ByteArray) (position stop : Nat) (value : UInt64) (dropped : Nat := 0) : Digits :=
  if h : position < stop then
    let byte := byteAt data position
    if isDigit byte then
      if value < 1000000000000000000 then digits data (position + 1) stop (value * 10 + (byte - 48).toUInt64) dropped
      else digits data (position + 1) stop value (dropped + 1)
    else { value, dropped, next := position }
  else { value, dropped, next := position }
termination_by stop - position

/-- A number in another base, such as `16#FFFE`. -/
def radixNumber? (data : ByteArray) (base : Nat) (position stop : Nat) : Option Value :=
  if base < 2 || base > 36 || position ≥ stop || stop - position > 40 then none
  else
    go position 0 (stop - position)
where
  go (position value : Nat) : (left : Nat) → Option Value
    | 0 =>
      if value < 2 ^ 31 then some (.int value) else if value < 2 ^ 32 then some (.int ((value : Int) - 2 ^ 32)) else none
    | left + 1 =>
      let byte := byteAt data position
      let digit :=
        if isDigit byte then (byte - 48).toNat
        else if 97 ≤ byte && byte ≤ 122 then (byte - 87).toNat
        else if 65 ≤ byte && byte ≤ 90 then (byte - 55).toNat
        else 99
      if digit < base then go (position + 1) (value * base + digit) left else none

/-- Reads a word as a number if it is one. -/
def number? (data : ByteArray) (start stop : Nat) : Option Value :=
  let first := byteAt data start
  let isNegative := first == 45
  let begin_ := if isNegative || first == 43 then start + 1 else start
  let whole := digits data begin_ stop 0
  let sign (value : Float) : Float := if isNegative then -value else value
  if whole.next == stop && whole.next > begin_ then
    if whole.dropped == 0 && whole.value ≤ 2147483647 then
      let value : Int := whole.value.toNat
      some (.int (if isNegative then -value else value))
    else if whole.dropped == 0 && whole.value == 2147483648 && isNegative then some (.int smallestInt)
    else some (.ofFloat (sign (scaled whole.value whole.dropped)))
  else if byteAt data whole.next == 35 && begin_ == start && whole.value ≤ 36 then
    radixNumber? data whole.value.toNat (whole.next + 1) stop
  else
    let part :=
      if whole.next < stop && byteAt data whole.next == 46 then digits data (whole.next + 1) stop whole.value whole.dropped
      else whole
    let hasPoint := part.next > whole.next
    let places := if hasPoint then part.next - whole.next - 1 else 0
    if whole.next == begin_ && places == 0 then none
    else
      let exponent : Int := (part.dropped : Int) - places
      if part.next == stop then
        if hasPoint then some (.ofFloat (sign (scaled part.value exponent))) else none
      else
        let letter := byteAt data part.next
        if letter == 101 || letter == 69 then
          let at_ := part.next + 1
          let mark := if at_ < stop then byteAt data at_ else 0
          let from_ := if mark == 45 || mark == 43 then at_ + 1 else at_
          let power := digits data from_ stop 0
          if power.next == stop && stop > from_ then
            let power : Int := if power.value > 9999 then 9999 else power.value.toNat
            some (.ofFloat (sign (scaled part.value (exponent + (if mark == 45 then -power else power)))))
          else none
        else none

/-- The end of a `<~ ~>` string, given the byte after its opening. -/
def findTilde (data : ByteArray) (position : Nat) : Nat :=
  skipWhile (· != 126) data position

/-- One white space ends a word and goes with it, and two of them do where they make up one end of a line. -/
@[inline] def afterWord (data : ByteArray) (stop : Nat) : Nat :=
  let byte := byteAt data stop
  if stop < data.size && isSpace byte then
    if byte == 13 && byteAt data (stop + 1) == 10 then stop + 2 else stop + 1
  else stop

/-- Reads the first token at or after `position`, and returns where the next one may start. -/
def next (data : ByteArray) (position : Nat) : Token × Nat :=
  let start := Pdf.Syntax.skipSpace data position
  if h : start < data.size then
    let byte := data[start]
    let second := byteAt data (start + 1)
    if isRegular byte then
      let stop := skipWhile isRegular data start
      let canBeNumber := isDigit byte || byte == 45 || byte == 46 || byte == 43
      let token := if canBeNumber then (number? data start stop).elim (.word start stop) .number else .word start stop
      (token, afterWord data stop)
    else if byte == 47 then
      if second == 47 then
        let stop := skipWhile isRegular data (start + 2)
        (.immediate (start + 2) stop, afterWord data stop)
      else
        let stop := skipWhile isRegular data (start + 1)
        (.literal (start + 1) stop, afterWord data stop)
    else if byte == 123 then (.openBrace, start + 1)
    else if byte == 125 then (.closeBrace, start + 1)
    else if byte == 91 || byte == 93 then (.word start (start + 1), start + 1)
    else if byte == 40 then
      let (bytes, stop) := Pdf.Syntax.literalString data (start + 1)
      if stop ≥ data.size && byteAt data (stop - 1) != 41 then (.damaged, stop) else (.string bytes, stop)
    else if byte == 60 then
      if second == 60 then (.word start (start + 2), start + 2)
      else if second == 126 then
        let stop := findTilde data (start + 2)
        if stop < data.size then (.string (Pdf.Filter.ascii85 (data.extract (start + 2) (stop + 1))), min data.size (stop + 2))
        else (.damaged, stop)
      else
        let (bytes, stop) := Pdf.Syntax.hexString data (start + 1)
        if stop ≥ data.size && byteAt data (stop - 1) != 62 then (.damaged, stop) else (.string bytes, stop)
    else if byte == 62 && second == 62 then (.word start (start + 2), start + 2)
    else (.damaged, start + 1)
  else (.done, start)

end Scanner

end Ps
