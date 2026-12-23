import Biber.Unicode

/-!
# Encodings of files

A document says which encodings its databases and its reference list have. Biber leaves both to Perl, so its messages are about what
Perl cannot read. `lake exe biber-data` made `Biber/Unicode/encodings.txt`, which has the encodings with one byte for each character.
-/

namespace Biber

/-- A way to write characters as bytes. -/
structure Encoding where
  /-- What Perl calls it. -/
  name : String
  /-- What the bytes from 0x80 on stand for, if every character is one byte. U+FFFD is no character. -/
  upper? : Option (Array Char) := none
  /-- The bytes of these characters. -/
  bytes : Std.HashMap Char UInt8 := {}

namespace Encoding

/-! ## Names -/

/-- Other names than those of Perl, without hyphens. Biber takes NeXT's encoding for that of the Macintosh. -/
private def otherNames : List (String × String) := [
  ("latin1", "iso88591"), ("latin2", "iso88592"), ("latin3", "iso88593"), ("latin4", "iso88594"), ("latin5", "iso88599"),
  ("latin6", "iso885910"), ("latin7", "iso885913"), ("latin8", "iso885914"), ("latin9", "iso885915"), ("latin10", "iso885916"),
  ("tis620", "iso885911"), ("ansinew", "cp1252"), ("winlatin1", "cp1252"), ("applemac", "macroman"), ("xmacroman", "macroman"),
  ("next", "macroman"), ("macce", "maccentraleurroman"), ("usascii", "ascii"), ("xascii", "ascii"), ("utf8x", "utf8"),
  ("lutf8", "utf8"), ("utf8strict", "utf8")]

/-- A name without what doesn't count in it. -/
private def plain (name : String) : String :=
  let name := ((name.toLower.replace "-" "").replace "_" "")
  let name := if name.startsWith "isolatin" then (name.drop 3).copy else name
  let name := ["windows", "ibm"].foldl (init := name) fun name start => (name.dropPrefix? start).elim name fun number => s!"cp{number}"
  (otherNames.lookup name).getD name

private def ofUpper (name : String) (upper : Array Char) : Encoding where
  name
  upper? := some upper
  bytes := .ofList ((upper.toList.mapIdx fun k c => (c, (128 + k).toUInt8)).filter (·.1 != '\uFFFD'))

/-- The encoding that a name stands for. In Perl's `utf8` more is allowed than in its `UTF-8`. -/
def ofName? (name : String) : Option Encoding :=
  match plain name with
  | "utf8" => some { name := if name.toLower == "utf8" then "utf8" else "UTF-8" }
  | "ascii" => some (ofUpper "ascii" (.replicate 128 '\uFFFD'))
  | wanted => ((include_str "Unicode/encodings.txt").splitOn "\n").findSome? fun line => do
    let name := (line.takeWhile (· != ' ')).copy
    guard (!name.isEmpty && plain name == wanted)
    let ranges := (line.drop (name.length + 1)).copy.toUTF8
    return ofUpper name <| Unicode.foldNumbers ranges 0 ranges.size #[] fun upper mark number =>
      if mark == '-' then
        let first := (upper.back?.getD '\uFFFD').toNat
        upper ++ (List.range' (first + 1) (number.toNat - first)).map Char.ofNat
      else upper.push (.ofNat number.toNat)

def isUnicode (encoding : Encoding) : Bool := encoding.upper?.isNone

/-! ## Reading -/

private def isContinuation (byte : UInt8) : Bool := byte &&& 0xC0 == 0x80

/-- How many bytes a character should have that starts with this one. -/
private def lengthOf (first : UInt8) : Nat :=
  if first < 0xC0 then 1 else if first < 0xE0 then 2 else if first < 0xF0 then 3 else if first < 0xF8 then 4
  else if first < 0xFC then 5 else if first < 0xFE then 6 else 1

/-- The number that some bytes stand for in UTF-8, if they are the shortest way to write it. Numbers above those of Unicode are written
in the same way. -/
private def number? (bytes : List UInt8) : Option Nat := do
  let first :: rest := bytes | none
  guard (bytes.length == lengthOf first && (first < 0x80 || first >= 0xC0 && first < 0xFE))
  let start := if first < 0x80 then first.toNat else first.toNat % 2 ^ (7 - bytes.length)
  let number := rest.foldl (init := start) fun number byte => number * 64 + byte.toNat % 64
  guard (number >= [0, 0x80, 0x800, 0x10000, 0x200000, 0x4000000].getD rest.length 0)
  return number

/-- Whether a number is one of those that Unicode keeps free forever. -/
private def isNoncharacter (number : Nat) : Bool :=
  number % 0x10000 >= 0xFFFE || number >= 0xFDD0 && number <= 0xFDEF

private def shown (bytes : List UInt8) : String :=
  String.join (bytes.map fun byte => s!"\\x{(String.ofList (Nat.toDigits 16 byte.toNat)).toUpper}")

/-- Reads UTF-8. An error has the first bytes that are something else. The bytes of a number that is not a character become null
characters, which the parser reports like Biber's, unless it has to be one. -/
private partial def decodeUtf8 (bytes : ByteArray) (isStrict : Bool) : Except String String :=
  if h : bytes.IsValidUTF8 then
    let text := String.fromUTF8 bytes h
    if isStrict && text.any (isNoncharacter ·.toNat) then go 0 "" else .ok text
  else go 0 ""
where
  go (position : Nat) (text : String) : Except String String :=
    if position >= bytes.size then .ok text else
    let first := bytes[position]!
    let rest := (bytes.extract (position + 1) (position + lengthOf first)).toList.takeWhile isContinuation
    match number? (first :: rest) with
    | some number =>
      if isStrict && (!number.isValidChar || isNoncharacter number) then .error (shown (first :: rest)) else
      go (position + 1 + rest.length) (if number.isValidChar then text.push (.ofNat number) else text.pushn '\x00' (1 + rest.length))
    | none => .error (shown (first :: rest))

/-- Reads a text. An error is what Perl says about bytes that it cannot read. -/
def decode (encoding : Encoding) (bytes : ByteArray) : Except String String :=
  let result := match encoding.upper? with
    | none => decodeUtf8 bytes (encoding.name == "UTF-8")
    | some upper => bytes.foldlM (init := "") fun text byte =>
      if byte < 0x80 then return text.push (.ofNat byte.toNat) else
      match upper[byte.toNat - 128]?.filter (· != '\uFFFD') with
      | some c => return text.push c
      | none => .error (shown [byte])
  result.mapError fun bytes => s!"{encoding.name} \"{bytes}\" does not map to Unicode"

/-! ## Writing -/

/-- Whether there are bytes for all characters of a text. -/
def canWrite (encoding : Encoding) (text : String) : Bool :=
  encoding.isUnicode || text.all fun c => c.val < 0x80 || encoding.bytes.contains c

/-- Writes a text. A character without a byte becomes its number as Perl writes it, such as `\x{20ac}`. -/
def encode (encoding : Encoding) (text : String) : ByteArray :=
  if encoding.isUnicode then text.toUTF8 else
  text.foldl (init := .emptyWithCapacity text.utf8ByteSize) fun bytes c =>
    if c.val < 0x80 then bytes.push c.toNat.toUInt8 else
    match encoding.bytes[c]? with
    | some byte => bytes.push byte
    | none =>
      let digits := String.ofList (Nat.toDigits 16 c.toNat)
      bytes ++ s!"\\x\{{"".pushn '0' (4 - digits.length)}{digits}}".toUTF8

end Encoding

end Biber
