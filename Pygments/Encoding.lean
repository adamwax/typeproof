/-!
# Encodings: how the characters of a file are written
-/

namespace Pygments

/-- A line for each encoding that has a byte for every character: its names, and its characters from 128 on. -/
private def tables : List String := (include_str "Tables/encodings.txt").splitOn "\n"

structure Encoding where
  /-- Reads the text of a file, or finds a byte in it that is wrong. -/
  decode : ByteArray → Option String
  /-- Writes a text, unless it has a character that cannot be written. -/
  encode : String → Option ByteArray

/-- An encoding in which each byte is a character. The first half is ASCII. -/
private def singleBytes (upper : Array Char) : Encoding where
  decode bytes := bytes.data.foldlM (init := "") fun text byte =>
    if byte < 128 then some (text.push (.ofNat byte.toNat))
    else do
      let c ← upper[byte.toNat - 128]?
      guard (c != '\ufffd')
      return text.push c
  encode text := text.toList.foldlM (init := .empty) fun bytes c => do
    let byte ← if c.toNat < 128 then some c.toNat else (upper.idxOf? c).map (128 + ·)
    return bytes.push byte.toUInt8

/-- The encoding with a name, if it is known. It has the names that Python has for it, and only their letters and digits
count. -/
def encoding? (name : String) : Option Encoding :=
  let name := String.ofList (name.toLower.toList.filter (·.isAlphanum))
  if ["utf8", "u8", "utf", "utf8sig", "cp65001"].contains name then
    some { decode := String.fromUTF8?, encode := fun text => some text.toUTF8 } else
  tables.findSome? fun line =>
    match line.splitOn "\t" with
    | names :: characters => do
      guard ((names.splitOn " ").contains name)
      return singleBytes ("\t".intercalate characters).toList.toArray
    | [] => none

end Pygments
