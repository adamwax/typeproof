import Biber.Unicode

/-!
# Addresses

TeX documents can only link to addresses in ASCII. Other characters are written as `%` and hexadecimal digits, except in the
names of hosts, where Punycode is used (RFC 3492).
-/

namespace Biber.Address

/-! ## Punycode -/

private def base : Nat := 36

private def digit (n : Nat) : Char := if n < 26 then .ofNat ('a'.toNat + n) else .ofNat ('0'.toNat + n - 26)

/-- The threshold between the last digit of a number and the others. -/
private def threshold (k bias : Nat) : Nat := if k <= bias then 1 else if k >= bias + 26 then 26 else k - bias

private def adapt (delta count : Nat) (isFirst : Bool) : Nat :=
  let delta := if isFirst then delta / 700 else delta / 2
  let rec go (delta k fuel : Nat) : Nat :=
    match fuel with
    | 0 => k
    | fuel + 1 => if delta > (base - 1) * 26 / 2 then go (delta / (base - 1)) (k + base) fuel else k + base * delta / (delta + 38)
  go (delta + delta / count) 0 64

private def number (n bias : Nat) : String :=
  let rec go (n k : Nat) (digits : String) (fuel : Nat) : String :=
    let t := threshold k bias
    match fuel with
    | 0 => digits
    | fuel + 1 => if n < t then digits.push (digit n) else go ((n - t) / (base - t)) (k + base) (digits.push (digit (t + (n - t) % (base - t)))) fuel
  go n base "" 64

/-- One part of the name of a host with other characters than ASCII. -/
private def punycode (label : String) : String := Id.run do
  let characters := label.toList
  let basic := characters.filter (·.val < 128)
  let mut result := String.ofList basic ++ if basic.isEmpty then "" else "-"
  let mut delta := 0
  let mut bias := 72
  let mut done := basic.length
  let mut next := 128
  for point in ((characters.map (·.toNat)).filter (· >= 128)).toArray.qsort (· < ·) do
    if point < next then continue
    delta := delta + (point - next) * (done + 1)
    for c in characters do
      if c.toNat < point then delta := delta + 1
      else if c.toNat == point then
        result := result ++ number delta bias
        bias := adapt delta (done + 1) (done == basic.length)
        delta := 0
        done := done + 1
    delta := delta + 1
    next := point + 1
  return "xn--" ++ result

private def isAscii (text : String) : Bool := text.all fun c : Char => c.val < 128

private def host (name : String) : String :=
  if isAscii name then name else
  ".".intercalate ((name.splitOn ".").map fun label =>
    let label := Unicode.nfc (Unicode.lowerCase label)
    if isAscii label then label else punycode label)

/-! ## Escapes -/

private def isOneOf (characters : String) (c : Char) : Bool :=
  characters.toList.contains c

private def isAllowed (c : Char) : Bool :=
  c.isAlphanum || isOneOf "!#$%&'()*+,-./:;=?@_~" c

private def escape (text : String) : String :=
  let hex (n : UInt8) : Char := if n < 10 then .ofNat (48 + n.toNat) else .ofNat (55 + n.toNat)
  text.foldl (init := "") fun result c =>
    if isAllowed c then result.push c else
    c.toString.toUTF8.foldl (init := result) fun result byte => ((result.push '%').push (hex (byte >>> 4))).push (hex (byte &&& 15))

/-- Writes an address with characters that are allowed in addresses. Escapes in it stay as they are. -/
def encode (address : String) : String :=
  match address.splitOn "://" with
  | scheme :: first :: rest =>
    if scheme.isEmpty || !scheme.all Char.isAlpha then escape address else
    let text := "://".intercalate (first :: rest)
    let authority := (text.takeWhile fun c : Char => !isOneOf "/?#" c).copy
    let path := (text.drop authority.length).copy
    let (user, place) := match authority.splitOn "@" with
      | [user, place] => (escape user ++ "@", place)
      | _ => ("", authority)
    let isPlain := place.all fun c : Char => c.isAlphanum || c.val >= 128 || isOneOf "-._:[]" c
    scheme ++ "://" ++ user ++ (if isPlain then host place else escape place) ++ escape path
  | _ => escape address

end Biber.Address
