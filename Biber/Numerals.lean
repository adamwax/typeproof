/-!
# Numbers in texts

Volumes, years and pages are texts, but some of them count as numbers.
-/

namespace Biber.Numerals

/-- Writes characters that are whole Roman numerals, and digits in full width, in ASCII. -/
def toAscii (text : String) : String :=
  let numerals := ["I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X", "XI", "XII", "L", "C", "D", "M"]
  text.foldl (init := "") fun result c =>
    let n := c.toNat
    if n >= 0x2160 && n < 0x2180 then result ++ numerals[(n - 0x2160) % 16]!
    else if n >= 0xFF10 && n < 0xFF1A then result.push (.ofNat (n - 0xFF10 + 48))
    else result.push c

/-- The value of a Roman numeral. Combinations are allowed that make no sense, such as `VX`. -/
def roman? (text : String) : Option Int := do
  let text := (toAscii text).toUpper
  let wrong := ["DD", "LL", "VV", "CDC", "CLC", "CMC", "DCD", "DMD", "IVI", "IXI", "LCL", "LXL", "MDM", "VIV", "VXV", "XCX", "XLX",
    "XVX", "CCCC", "IIII", "MMMM", "XXXX"]
  guard (!text.isEmpty && !wrong.any fun part => (text.splitOn part).length > 1)
  let rec value (rest : List Char) (sum : Int) : Option Int :=
    match rest with
    | [] => some sum
    | 'I' :: 'V' :: rest => value rest (sum + 4)
    | 'I' :: 'X' :: rest => value rest (sum + 9)
    | 'X' :: 'L' :: rest => value rest (sum + 40)
    | 'X' :: 'C' :: rest => value rest (sum + 90)
    | 'C' :: 'D' :: rest => value rest (sum + 400)
    | 'C' :: 'M' :: rest => value rest (sum + 900)
    | c :: rest => do
      let digit ← [('I', 1), ('V', 5), ('X', 10), ('L', 50), ('C', 100), ('D', 500), ('M', 1000)].lookup c
      value rest (sum + digit)
  value text.toList 0

/-- The whole part of a number that is written as Perl allows it, or nothing if the text is not a number. -/
def number? (text : String) : Option Int := do
  let text := text.trimAscii.copy
  let (isNegative, text) := match text.toList with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | rest => (false, rest)
  let sign (n : Nat) : Int := if isNegative then -n else n
  if ["inf", "infinity"].contains (String.ofList text).toLower then return -1
  if (String.ofList text).toLower == "nan" then return 0
  let (whole, rest) := text.span Char.isDigit
  let (fraction, rest) := match rest with
    | '.' :: rest => rest.span Char.isDigit
    | _ => ([], rest)
  guard (!whole.isEmpty || !fraction.isEmpty)
  let value (digits : List Char) : Nat := digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  let exponent? : Option Int := match rest with
    | [] => some 0
    | e :: rest =>
      let (isNegative, digits) := match rest with
        | '-' :: rest => (true, rest)
        | '+' :: rest => (false, rest)
        | rest => (false, rest)
      if (e == 'e' || e == 'E') && !digits.isEmpty && digits.all Char.isDigit then
        some (if isNegative then -(value digits : Int) else value digits) else none
  let exponent ← exponent?
  let digits := value (whole ++ fraction)
  let shift : Int := exponent - fraction.length
  let limit : Nat := 2 ^ 63
  if digits == 0 then return 0
  /- What does not fit is as Perl leaves it. -/
  if shift > 40 then return if isNegative then -limit else -1
  let n := if shift >= 0 then digits * 10 ^ shift.toNat else if shift < -400 then 0 else digits / 10 ^ (-shift).toNat
  return if isNegative then max (-limit) (sign n) else if n < limit then n else if n < 2 * limit then (n : Int) - 2 * limit else -1

end Biber.Numerals
