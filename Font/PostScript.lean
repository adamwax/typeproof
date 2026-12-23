import Pdf.Syntax

/-! The part of PostScript's syntax that Type 1 fonts and encoding files are written in. -/

namespace Font.PostScript

open Pdf (Decimal)

scoped instance (value : Nat) : OfNat Decimal value := ⟨{ mantissa := value, places := 0 }⟩

scoped instance : Mul Decimal :=
  ⟨fun x y => { mantissa := x.mantissa * y.mantissa, places := x.places + y.places }⟩

scoped instance : Add Decimal := ⟨fun x y =>
  let places := max x.places y.places
  { mantissa := x.mantissa * 10 ^ (places - x.places) + y.mantissa * 10 ^ (places - y.places), places }⟩

inductive Token where
  | number (value : Decimal)
  /-- A name after a slash, which stands for itself. -/
  | literal (name : String)
  /-- A name to look up and run. Brackets and braces are names of one character. -/
  | word (name : String)
  | string
deriving BEq, Inhabited

/-- A token and the bytes it takes up. -/
structure Lexeme where
  token : Token
  start : Nat
  stop : Nat
deriving Inhabited

/-- The value of digits in some radix up to 36. -/
def natural? (radix : Nat) (digits : String) : Option Nat :=
  if digits.isEmpty then none
  else digits.foldl (init := some 0) fun value digit => do
    let value ← value
    let digit ←
      if digit.isDigit then some (digit.toNat - '0'.toNat)
      else if digit.isAlpha then some (digit.toUpper.toNat - 'A'.toNat + 10)
      else none
    guard (digit < radix)
    return value * radix + digit

def integer? (text : String) : Option Int :=
  match text.front with
  | '-' => (natural? 10 (text.drop 1).toString).map (-·)
  | '+' => natural? 10 (text.drop 1).toString
  | _ => natural? 10 text

/-- The value of a number such as `-12`, `.167`, `1e-3`, or `8#101`. -/
def number? (text : String) : Option Decimal := do
  let first := text.front
  guard (first.isDigit || first == '-' || first == '+' || first == '.')
  if let some value := integer? text then return { mantissa := value, places := 0 }
  if let [radix, digits] := text.splitOn "#" then
    return { mantissa := ← natural? (← natural? 10 radix) digits, places := 0 }
  let (text, exponent) ← match text.toLower.splitOn "e" with
    | [text] => some (text, 0)
    | [text, exponent] => some (text, ← integer? exponent)
    | _ => none
  let (whole, fraction) ← match text.splitOn "." with
    | [whole] => some (whole, "")
    | [whole, fraction] => some (whole, fraction)
    | _ => none
  guard (fraction.all Char.isDigit)
  let mantissa ← integer? (whole ++ fraction)
  let places := fraction.length - exponent
  return { mantissa := mantissa * 10 ^ (-places).toNat, places := places.toNat }

/-- Writes a number with no more digits than it needs. -/
def showNumber (value : Decimal) : String := Id.run do
  let mut { mantissa, places } := value
  while places > 0 && mantissa % 10 == 0 do
    mantissa := mantissa / 10
    places := places - 1
  let digits := toString mantissa.natAbs
  let digits := "".pushn '0' (places + 1 - digits.length) ++ digits
  let split := digits.length - places
  let sign := if mantissa < 0 then "-" else ""
  let point := if places == 0 then "" else "."
  return sign ++ (digits.take split).toString ++ point ++ (digits.drop split).toString

/-- Reads the first token at or after `position`. -/
def token? (data : ByteArray) (position : Nat) : Option Lexeme := do
  let start := Pdf.Syntax.skipSpace data position
  guard (start < data.size)
  let first := Pdf.Syntax.byteAt data start
  let regular (from_ : Nat) : String × Nat :=
    let stop := Pdf.Syntax.skipWhile Pdf.Syntax.isRegular data from_
    (Pdf.Syntax.latin1 (data.extract from_ stop), stop)
  if first == '/'.toUInt8 then
    let (name, stop) := regular (start + 1)
    return { token := .literal name, start, stop }
  else if first == '('.toUInt8 then
    return { token := .string, start, stop := (Pdf.Syntax.literalString data (start + 1)).2 }
  else if Pdf.Syntax.isRegular first then
    let (text, stop) := regular start
    return { token := (number? text).elim (.word text) .number, start, stop }
  else
    return { token := .word (.singleton (.ofNat first.toNat)), start, stop := start + 1 }

/-- The bytes of program text, whose characters are all below 256. -/
def bytes (text : String) : ByteArray :=
  text.foldl (init := .emptyWithCapacity text.length) fun out char => out.push char.toNat.toUInt8

end Font.PostScript
