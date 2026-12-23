import Pdf.Syntax

/-! Writing PDF's object syntax. Every function here appends to the bytes it is given. -/

namespace Pdf.Serialize

@[inline] def text (words : String) (out : ByteArray) : ByteArray :=
  out ++ words.toUTF8

def natural (value : Nat) (out : ByteArray) : ByteArray :=
  text (toString value) out

def integer (value : Int) (out : ByteArray) : ByteArray :=
  text (toString value) out

/-- Leaves out zeros that say nothing. -/
def decimal (value : Decimal) (out : ByteArray) : ByteArray :=
  let whole := value.mantissa.natAbs / 10 ^ value.places
  let part := value.mantissa.natAbs % 10 ^ value.places
  let out := if value.mantissa < 0 then out.push '-'.toUInt8 else out
  let out := natural whole out
  if part == 0 then out else fraction part value.places (out.push '.'.toUInt8)
where
  fraction (part : Nat) : (places : Nat) → ByteArray → ByteArray
    | 0, out => out
    | places + 1, out =>
      if part == 0 then out
      else fraction (part % 10 ^ places) places (out.push ('0'.toUInt8 + (part / 10 ^ places).toUInt8))

def hexDigit (value : UInt8) : UInt8 :=
  if value < 10 then '0'.toUInt8 + value else 'A'.toUInt8 + (value - 10)

/-- Two bytes, in hexadecimal. -/
def hexWord (value : Nat) : String :=
  Nat.fold 4 (init := "") fun index _ out => out.push (.ofNat (hexDigit (value / 16 ^ (3 - index) % 16).toUInt8).toNat)

/-- UTF-16, in hexadecimal. -/
def utf16 (text : String) : String :=
  text.foldl (init := "") fun out letter =>
    let value := letter.toNat
    if value < 0x10000 then out ++ hexWord value
    else out ++ hexWord (0xd800 + (value - 0x10000) / 1024) ++ hexWord (0xdc00 + (value - 0x10000) % 1024)

/-- A name holds one character for each of its bytes. -/
def name (letters : String) (out : ByteArray) : ByteArray :=
  letters.foldl (init := out.push '/'.toUInt8) fun out letter =>
    let byte := letter.toNat.toUInt8
    if 33 ≤ byte && byte ≤ 126 && byte != '#'.toUInt8 && Syntax.isRegular byte then out.push byte
    else (out.push '#'.toUInt8).push (hexDigit (byte >>> 4)) |>.push (hexDigit (byte &&& 15))

/-- One byte of a string. Line ends are escaped because a reader takes a bare carriage return for a line feed, and
Ghostscript takes two line feeds for one. -/
@[inline] def stringByte (byte : UInt8) (out : ByteArray) : ByteArray :=
  if byte == 13 then (out.push '\\'.toUInt8).push 'r'.toUInt8
  else if byte == 10 then (out.push '\\'.toUInt8).push 'n'.toUInt8
  else if byte == '('.toUInt8 || byte == ')'.toUInt8 || byte == '\\'.toUInt8 then
    (out.push '\\'.toUInt8).push byte
  else out.push byte

def string (bytes : ByteArray) (out : ByteArray) : ByteArray :=
  (bytes.foldl (init := out.push '('.toUInt8) fun out byte => stringByte byte out).push ')'.toUInt8

def reference (number generation : Nat) (out : ByteArray) : ByteArray :=
  text " R" (natural generation ((natural number out).push 32))

mutual

/-- Writes an object as it stands inside others, where a stream can only be its dictionary. -/
partial def object (value : Object) (out : ByteArray) : ByteArray :=
  match value with
  | .null => text "null" out
  | .bool value => text (toString value) out
  | .int value => integer value out
  | .real value => decimal value out
  | .name letters => name letters out
  | .string bytes => string bytes out
  | .array items =>
    let out := items.foldl (init := out.push '['.toUInt8) fun out item =>
      object item (if Syntax.byteAt out (out.size - 1) == '['.toUInt8 then out else out.push 32)
    out.push ']'.toUInt8
  | .dict entries | .stream entries _ => text " >>" (items entries (text "<<" out))
  | .ref number generation => reference number generation out

/-- Writes the entries of a dictionary without its brackets. -/
partial def items (entries : Dict) (out : ByteArray) : ByteArray :=
  entries.entries.foldl (init := out) fun out (key, value) =>
    object value ((name key (out.push 32)).push 32)

end

end Pdf.Serialize
