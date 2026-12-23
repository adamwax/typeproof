import Std.Data.HashMap
import Pdf.File

namespace Pdf

/-- What a CMap says about character codes: how to split a string into them, which CID each has, and
which text each stands for. -/
structure CMap where
  /-- The length in bytes of the codes in a range, and its first and last code. -/
  spaces : Array (Nat × Nat × Nat) := #[]
  /-- The first and last code of a range, and the CID of its first. -/
  cids : Array (Nat × Nat × Nat) := #[]
  texts : Std.HashMap Nat String := {}
deriving Inhabited

namespace CMap

def number (bytes : ByteArray) : Nat :=
  bytes.foldl (init := 0) fun value byte => value * 256 + byte.toNat

/-- Decodes big-endian UTF-16. -/
def utf16 (bytes : ByteArray) : String :=
  go 0 "" (bytes.size / 2)
where
  unit (index : Nat) : Nat :=
    (Syntax.byteAt bytes (2 * index)).toNat * 256 + (Syntax.byteAt bytes (2 * index + 1)).toNat
  go (index : Nat) (text : String) : Nat → String
    | 0 => text
    | left + 1 =>
      let first := unit index
      if 0xd800 ≤ first && first < 0xdc00 && left > 0 then
        match left with
        | 0 => text
        | left + 1 =>
          let second := unit (index + 1)
          go (index + 2) (text.push (.ofNat (0x10000 + (first - 0xd800) * 1024 + (second - 0xdc00)))) left
      else go (index + 1) (text.push (.ofNat first)) left

/-- Text that no font has a part in: UTF-16 or UTF-8 if it starts by saying so. -/
def textString (bytes : ByteArray) : String :=
  let starts (mark : List UInt8) : Bool := (bytes.extract 0 mark.length).data.toList == mark
  if starts [0xfe, 0xff] then utf16 (bytes.extract 2 bytes.size)
  else if starts [0xef, 0xbb, 0xbf] then (String.fromUTF8? (bytes.extract 3 bytes.size)).getD ""
  else Syntax.latin1 bytes

/-- Adds `offset` to the last code point of a text, as ranges of a `ToUnicode` map do. -/
def advanceText (text : String) (offset : Nat) : String :=
  match text.toList.reverse with
  | [] => text
  | last :: rest => .ofList (.ofNat (last.toNat + offset) :: rest).reverse

/-- Applies one `end…` operator to the operands since the `begin…` before it. -/
def apply (map : CMap) (operator : String) (operands : Array Object) : CMap :=
  let bytes (index : Nat) : ByteArray := ((operands.getD index .null).toBytes?).getD .empty
  let nat (index : Nat) : Nat := ((operands.getD index .null).toNat?).getD 0
  let each (size : Nat) (step : CMap → Nat → CMap) : CMap :=
    (operands.size / size).fold (init := map) fun row _ map => step map (row * size)
  match operator with
  | "endcodespacerange" => each 2 fun map row =>
      { map with spaces := map.spaces.push ((bytes row).size, number (bytes row), number (bytes (row + 1))) }
  | "endcidrange" => each 3 fun map row =>
      { map with cids := map.cids.push (number (bytes row), number (bytes (row + 1)), nat (row + 2)) }
  | "endcidchar" => each 2 fun map row =>
      { map with cids := map.cids.push (number (bytes row), number (bytes row), nat (row + 1)) }
  | "endbfchar" => each 2 fun map row =>
      { map with texts := map.texts.insert (number (bytes row)) (utf16 (bytes (row + 1))) }
  | "endbfrange" => each 3 fun map row =>
      let first := number (bytes row)
      let count := min 65536 (number (bytes (row + 1)) + 1 - first)
      { map with texts := count.fold (init := map.texts) fun offset _ texts =>
          match operands.getD (row + 2) .null with
          | .array items => match (items.getD offset .null).toBytes? with
            | some text => texts.insert (first + offset) (utf16 text)
            | none => texts
          | .string text => texts.insert (first + offset) (advanceText (utf16 text) offset)
          | _ => texts }
  | _ => map

partial def parse (data : ByteArray) (position : Nat := 0) (operands : Array Object := #[])
    (map : CMap := {}) : CMap :=
  let start := Syntax.skipSpace data position
  if start ≥ data.size then map
  else
    let stop := Syntax.skipWhile Syntax.isRegular data start
    let isNumber := Syntax.isDigit (Syntax.byteAt data start) || Syntax.byteAt data start == '-'.toUInt8
    if stop > start && !isNumber then
      parse data stop #[] (map.apply (Syntax.latin1 (data.extract start stop)) operands)
    else match Syntax.object data start with
      | .ok (value, next) => if next > start then parse data next (operands.push value) map else map
      | .error _ => parse data (start + 1) operands map

/-- The codes of a string: each with its length in bytes. -/
def split (map : CMap) (text : ByteArray) : Array (Nat × Nat) :=
  go 0 #[] text.size
where
  go (position : Nat) (codes : Array (Nat × Nat)) : (budget : Nat) → Array (Nat × Nat)
    | 0 => codes
    | budget + 1 =>
      if position ≥ text.size then codes
      else
        let fits (length : Nat) : Bool :=
          let code := number (text.extract position (position + length))
          map.spaces.any fun (size, first, last) => size == length && first ≤ code && code ≤ last
        let length := ([1, 2, 3, 4].find? fits).getD
          (if map.spaces.isEmpty then 2 else (map.spaces.foldl (fun least space => min least space.1) 4))
        go (position + max 1 length)
          (codes.push (number (text.extract position (position + length)), length)) budget

def cid (map : CMap) (code : Nat) : Nat :=
  if map.cids.isEmpty then code
  else match map.cids.find? fun (first, last, _) => first ≤ code && code ≤ last with
    | some (first, _, cid) => cid + (code - first)
    | none => 0

end CMap

end Pdf
