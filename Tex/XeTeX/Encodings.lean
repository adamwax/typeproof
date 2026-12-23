import Biber.Unicode

/-!
# Encodings of files

XeTeX takes a file for UTF-8, or for UTF-16 if it starts like that, unless `\XeTeXinputencoding` or `\XeTeXdefaultencoding`
says something else. This follows `XeTeX_ext.c`.
-/

namespace Tex.XeTex

/-- How the bytes of a file stand for characters. -/
inductive Encoding where
  | utf8
  | utf16 (isBigEndian : Bool)
  /-- Each byte is a character. Those from 128 on are in `upper`, or have their number in Unicode if it is too short. -/
  | bytes (upper : Array UInt32 := #[])
deriving Inhabited

/-- The characters of a line. -/
structure Line where
  characters : Array UInt32
  /-- How many of them are only there because some bytes are not UTF-8. -/
  mistakes : Nat := 0
deriving Inhabited

/-- What stands for bytes that are no character. -/
abbrev replacement : UInt32 := 0xFFFD

namespace Encoding

/-- The encoding that a file starts like, and how many bytes at its start only say so. -/
def ofStart (bytes : ByteArray) : Encoding × Nat :=
  let first := bytes[0]?
  let second := bytes[1]?
  if first == some 0xFE && second == some 0xFF then (.utf16 true, 2)
  else if first == some 0xFF && second == some 0xFE then (.utf16 false, 2)
  else if first == some 0 && second != some 0 then (.utf16 true, 0)
  else if first != some 0 && second == some 0 then (.utf16 false, 0)
  else if first == some 0xEF && second == some 0xBB && bytes[2]? == some 0xBF then (.utf8, 3)
  else (.utf8, 0)

/-- The bytes from 128 to 159 in Windows' encoding for Western Europe. -/
private def windows1252 : Array UInt32 :=
  "€\x81‚ƒ„…†‡ˆ‰Š‹Œ\x8DŽ\x8F\x90‘’“”•–—˜™š›œ\x9DžŸ".toList.toArray.map (·.val)

/-- An encoding by the name that it has in ICU, where case and hyphens do not count. XeTeX knows many more of them. -/
def ofName? (name : String) : Option Encoding :=
  let name := String.ofList (name.toLower.toList.filter Char.isAlphanum)
  if name == "utf8" then some .utf8
  else if ["latin1", "iso88591", "l1", "ascii", "usascii"].contains name then some .bytes
  else if ["windows1252", "cp1252", "ibm5348"].contains name then some (.bytes windows1252)
  else none

/-- The unit of UTF-16 at a position. -/
private def unit (bytes : ByteArray) (isBigEndian : Bool) (i : Nat) : UInt32 :=
  let first := (bytes[i]?.getD 0).toUInt32
  let second := (bytes[i + 1]?.getD 0).toUInt32
  if isBigEndian then first <<< 8 ||| second else second <<< 8 ||| first

@[specialize] private partial def findLineEnd (width : Nat) (unit : Nat → UInt32) (size i : Nat) : Nat :=
  if i < size && unit i != 10 && unit i != 13 then findLineEnd width unit size (i + width) else min i size

/-- Where the line that starts at `start` ends, and where the next one starts. -/
def lineLimits (encoding : Encoding) (bytes : ByteArray) (start : Nat) : Nat × Nat :=
  match encoding with
  | .utf16 isBigEndian => find 2 (unit bytes isBigEndian)
  | _ => find 1 fun i => (bytes[i]?.getD 0).toUInt32
where
  @[inline] find (width : Nat) (unit : Nat → UInt32) : Nat × Nat :=
    let stop := findLineEnd width unit bytes.size start
    (stop, if unit stop == 13 && unit (stop + width) == 10 then stop + 2 * width else stop + width)

/-- Reads UTF-8 as XeTeX does, where a byte from 128 to 191 is a character if it does not continue one. -/
private partial def ofUtf8 (bytes : ByteArray) (i stop : Nat) (characters : Array UInt32) (mistakes : Nat := 0) : Line :=
  if i >= stop then { characters, mistakes } else
  let first := bytes.get! i
  let count := if first < 0xC0 then 0 else if first < 0xE0 then 1 else if first < 0xF0 then 2 else if first < 0xF8 then 3 else 4
  if count == 4 then ofUtf8 bytes (i + 1) stop (characters.push replacement) (mistakes + 1) else
  let start := if count == 0 then first else first % (0x40 >>> count.toUInt8)
  let (number, next) := continued count (i + 1) start.toUInt32
  if number > 0x10FFFF then ofUtf8 bytes next stop (characters.push replacement) (mistakes + 1)
  else ofUtf8 bytes next stop (characters.push number) mistakes
where
  /-- Reads up to `count` bytes that continue a character. If one is missing, the number is too large for a character. -/
  continued (count i : Nat) (number : UInt32) : UInt32 × Nat :=
    match count with
    | 0 => (number, i)
    | count + 1 =>
      if i < stop && bytes.get! i &&& 0xC0 == 0x80 then
        continued count (i + 1) (number <<< 6 ||| (bytes.get! i % 0x40).toUInt32)
      else (0xFFFFFFFF, i)

private partial def ofUtf16 (unit : Nat → UInt32) (i stop : Nat) (characters : Array UInt32) : Array UInt32 :=
  if i >= stop then characters else
  let first := unit i
  if first < 0xD800 || first > 0xDFFF then ofUtf16 unit (i + 2) stop (characters.push first) else
  let second := if i + 2 < stop then unit (i + 2) else 0
  if first < 0xDC00 && second >= 0xDC00 && second <= 0xDFFF then
    ofUtf16 unit (i + 4) stop (characters.push (0x10000 + 0x400 * (first - 0xD800) + (second - 0xDC00)))
  else ofUtf16 unit (i + 2) stop (characters.push replacement)

/-- The characters of the line between two positions. -/
def line (encoding : Encoding) (bytes : ByteArray) (start stop : Nat) : Line :=
  let characters := .emptyWithCapacity (stop - start)
  match encoding with
  | .utf8 => ofUtf8 bytes start stop characters
  | .utf16 isBigEndian => { characters := ofUtf16 (unit bytes isBigEndian) start stop characters }
  | .bytes upper => {
      characters := (bytes.extract start stop).foldl (init := characters) fun characters byte =>
        characters.push (if byte < 128 then byte.toUInt32 else upper[byte.toNat - 128]?.getD byte.toUInt32) }

end Encoding

/-- The positions of all lines in a file from the one at `start` on, after those that are known. -/
partial def lineStarts (bytes : ByteArray) (start : Nat := 0) (known : Array Nat := #[]) : Array Nat :=
  if start < bytes.size then lineStarts bytes (Encoding.lineLimits .utf8 bytes start).2 (known.push start) else known

/-- What `\XeTeXinputnormalization` does to a line: 1 stands for Unicode's normal form C, and 2 for D. -/
def normalize (form : Int32) (characters : Array UInt32) : Array UInt32 :=
  let normal? := if form == 1 then some Biber.Unicode.nfc else if form == 2 then some Biber.Unicode.nfd else none
  match normal? with
  | some normal =>
    if characters.all (·.toNat.isValidChar) then
      (normal (.ofList (characters.toList.map fun c => Char.ofNat c.toNat))).toList.toArray.map (·.val)
    else characters
  | none => characters

end Tex.XeTex
