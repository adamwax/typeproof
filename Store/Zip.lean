import Std.Time
import Collab.FileTree
import Pdf.Checksum
import Pdf.Deflate

/-!
Zip files, as PKWARE's APPNOTE.TXT describes them.

The files come one after another, each behind a header, and a list of all of them comes last. A program
that cannot go back to a header leaves out of it how long the file is, so only the list can be relied on.
-/

namespace Store.Zip

/-- Appends numbers, each with how many bytes it takes, least significant first. -/
def put (out : ByteArray) (numbers : List (Nat × Nat)) : ByteArray :=
  numbers.foldl (init := out) fun out (number, count) =>
    (List.range count).foldl (init := out) fun out i => out.push (number >>> (8 * i)).toUInt8

/-- Reads a number of `count` bytes. Those past the end of the data count as zero. -/
def get (data : ByteArray) (start count : Nat) : Nat :=
  (List.range count).foldr (init := 0) fun i rest => rest * 256 + (data[start + i]?.getD 0).toNat

/-- What each kind of record begins with. -/
def headerMark : Nat := 0x04034b50
def itemMark : Nat := 0x02014b50
def endMark : Nat := 0x06054b50
private def longEndMark : Nat := 0x06064b50
private def longEndPlaceMark : Nat := 0x07064b50

/-- Stands for a number that is too large for its four bytes and is written elsewhere. -/
def tooLong : Nat := 0xffffffff

/-- The same for the number of files, which has two bytes. -/
def tooMany : Nat := 0xffff

/-! ## Writing -/

/-- A zip that is being written. -/
structure Writer where
  /-- When all of its files were changed, as MS-DOS writes that. -/
  time : Nat
  /-- How many bytes of it there are. -/
  size : Nat := 0
  count : Nat := 0
  /-- The list for its end, as far as it goes. -/
  list : ByteArray := .empty

/-- A date and a time as MS-DOS writes them, which counts years from 1980 and has only the even seconds. -/
def timeOf (time : Std.Time.PlainDateTime) : Nat :=
  let date := (time.year.toInt - 1980).toNat <<< 9 ||| time.month.toNat <<< 5 ||| time.day.toNat
  date <<< 16 ||| time.hour.toNat <<< 11 ||| time.minute.toNat <<< 5 ||| time.second.toNat / 2

/--
Adds a file, or a folder if its path ends in a slash. Returns the bytes that come next. Fails if something is
too large for the numbers in a zip.
-/
def Writer.add (writer : Writer) (path : String) (content : ByteArray) :
    Except String (Writer × ByteArray) := do
  let name := path.toUTF8
  unless name.size < 0x10000 do throw s!"This path is too long for a zip: {path}"
  let deflated := Pdf.Flate.deflateTo .empty content
  let isDeflated := deflated.size < content.size
  let data := if isDeflated then deflated else content
  -- The version of the format, that names are in UTF-8, how the data is packed, and the rest.
  let facts := put .empty [(20, 2), (0x0800, 2), (if isDeflated then 8 else 0, 2), (writer.time, 4),
    ((Pdf.crc32 content).toNat, 4), (data.size, 4), (content.size, 4), (name.size, 2), (0, 2)]
  let header := put .empty [(headerMark, 4)] ++ facts ++ name
  -- Who may read and write it, as Unix and MS-DOS see that.
  let access := if path.endsWith "/" then 0o040755 <<< 16 ||| 0x10 else 0o100644 <<< 16
  let item := put .empty [(itemMark, 4), (20, 1), (3, 1)] ++ facts ++
    put .empty [(0, 6), (access, 4), (writer.size, 4)] ++ name
  let writer := { writer with
    size := writer.size + header.size + data.size
    count := writer.count + 1
    list := writer.list ++ item }
  unless max content.size (writer.size + writer.list.size) < tooLong && writer.count < tooMany do
    throw "The project is too large for a zip."
  return (writer, header ++ data)

/-- The bytes that end the zip. -/
def Writer.finish (writer : Writer) : ByteArray :=
  put writer.list [(endMark, 4), (0, 4), (writer.count, 2), (writer.count, 2),
    (writer.list.size, 4), (writer.size, 4), (0, 2)]

/-! ## Reading -/

/-- A file or folder, as the list of a zip describes it. -/
structure Item where
  /-- Its path from the top, which leads through folders only. That of a folder ends in a slash. -/
  path : String
  /-- Whether it is a link, which holds the path of a file from its own folder on. -/
  isLink : Bool
  /-- Where its header begins. -/
  header : Nat
  isDeflated : Bool
  /-- How many bytes it takes in the zip. -/
  packed : Nat
  /-- How many bytes it has. -/
  size : Nat
  checksum : UInt32
deriving Repr, Inhabited

private def damaged : String :=
  "The zip is damaged."

/-- Where the list of a zip begins and ends. -/
def findList (zip : ByteArray) : Except String (Nat × Nat) := do
  -- Behind the last record there may be a comment, which is as long as the record says.
  let isEnd (start : Nat) : Bool :=
    get zip start 4 == endMark && start + 22 + get zip (start + 20) 2 ≤ zip.size
  let some last := (List.range (min (zip.size - 21) 65536)).find? fun back => isEnd (zip.size - 22 - back)
    | throw "That is not a zip file."
  let last := zip.size - 22 - last
  let (size, start) := (get zip (last + 12) 4, get zip (last + 16) 4)
  let (size, start) ←
    if size != tooLong && start != tooLong then pure (size, start)
    else
      let place := last - 20
      let longLast := get zip (place + 8) 8
      unless get zip place 4 == longEndPlaceMark && get zip longLast 4 == longEndMark do throw damaged
      pure (get zip (longLast + 40) 8, get zip (longLast + 48) 8)
  if last < start + size then throw damaged
  return (start, start + size)

/-- The characters of the first PCs that follow ASCII. Old programs write names with them. -/
private def oldCharacters : Array Char :=
  ("ÇüéâäàåçêëèïîìÄÅÉæÆôöòûùÿÖÜ¢£¥₧ƒáíóúñÑªº¿⌐¬½¼¡«»░▒▓│┤╡╢╖╕╣║╗╝╜╛┐└┴┬├─┼╞╟╚╔╩╦╠═╬╧╨╤╥╙╘╒╓╫╪┘┌█▄▌▐▀" ++
    "αßΓπΣσµτΦΘΩδ∞φε∩≡±≥≤⌠⌡÷≈°∙·√ⁿ²■\u00a0").toList.toArray

/-- Whether a name is in UTF-8 is not always said, not even by macOS. -/
def decodeName (bytes : ByteArray) : String :=
  (String.fromUTF8? bytes).getD <| .ofList <| bytes.toList.map fun (byte : UInt8) =>
    if byte < 128 then .ofNat byte.toNat else oldCharacters[byte.toNat - 128]!

/-- Checks a path and writes it in one way only, without `.` and without two slashes in a row. -/
def cleanPath (path : String) (isWindows : Bool) : Except String String := do
  let written := path
  let path := if isWindows then path.map fun c => if c == '\\' then '/' else c else path
  let parts := ((path.split '/').toList.map (·.copy)).filter fun part => part != "" && part != "."
  if path.startsWith '/' || isWindows && (path.drop 1).startsWith ":/" || !parts.all Collab.nameAllowed then
    throw s!"The zip has a file that belongs outside of the project: {written}"
  return "/".intercalate parts ++ if path.endsWith '/' && !parts.isEmpty then "/" else ""

/-- Where the data of an extra field begins, which is looked for from `start` on. -/
def findExtra (zip : ByteArray) (tag start stop : Nat) : Option Nat :=
  if start < stop then
    if get zip start 2 == tag then some (start + 4)
    else findExtra zip tag (start + 4 + get zip (start + 2) 2) stop
  else none
termination_by stop - start

/-- Reads the item at `start`. Returns also how many bytes it takes in the list. -/
def readItem (zip : ByteArray) (start stop : Nat) : Except String (Item × Nat) := do
  let number (offset count : Nat) : Nat := get zip (start + offset) count
  let (system, flags, method, access) := (number 5 1, number 8 2, number 10 2, number 38 4)
  let nameEnd := start + 46 + number 28 2
  let extraEnd := nameEnd + number 30 2
  let next := extraEnd + number 32 2
  unless number 0 4 == itemMark && next ≤ stop do throw damaged
  let isWindows := system != 3 && system != 19
  let path ← cleanPath (decodeName (zip.extract (start + 46) nameEnd)) isWindows
  if flags &&& 1 == 1 then throw "The zip is encrypted. Make one without a password."
  unless method == 0 || method == 8 do
    throw s!"The zip has a file that is packed in an unusual way: {path}. Make a plain zip."
  -- Numbers that are too long for their places follow one another in a field of their own.
  let long := (findExtra zip 1 nameEnd extraEnd).getD extraEnd
  let (size, long) := if number 24 4 == tooLong then (get zip long 8, long + 8) else (number 24 4, long)
  let (packed, long) := if number 20 4 == tooLong then (get zip long 8, long + 8) else (number 20 4, long)
  let header := if number 42 4 == tooLong then get zip long 8 else number 42 4
  let checksum := (number 16 4).toUInt32
  return ({ path, isLink := access >>> 28 == 0o12, header, isDeflated := method == 8, packed, size, checksum }, next - start)

def readItems (zip : ByteArray) (most start stop : Nat) (items : Array Item) :
    Except String (Array Item) := do
  if start < stop then
    if most ≤ items.size then throw s!"The zip has more than {most} files and folders."
    let (item, size) ← readItem zip start stop
    if 0 < size then readItems zip most (start + size) stop (items.push item)
    else throw damaged
  else return items
termination_by stop - start

/-- What is in a zip. Fails with a reason if that is more than `most` files and folders. -/
def items (zip : ByteArray) (most : Nat) : Except String (Array Item) := do
  let (start, stop) ← findList zip
  readItems zip most start stop #[]

/-- What a file holds. That is exactly as much as its size says, or this fails. -/
def Item.content (item : Item) (zip : ByteArray) : Except String ByteArray := do
  let damaged := s!"The zip is damaged: {item.path} cannot be unpacked."
  unless get zip item.header 4 == headerMark do throw damaged
  let start := item.header + 30 + get zip (item.header + 26) 2 + get zip (item.header + 28) 2
  if zip.size < start + item.packed then throw damaged
  let data := zip.extract start (start + item.packed)
  let content :=
    if item.isDeflated then
      -- It stops at the size that the zip claims, because a small file can stand for any amount of data.
      match Pdf.Flate.inflateFrom data 0 item.size with
      | { out, result := .ok _ } => some out
      | _ => none
    else some data
  let some content := content | throw damaged
  unless content.size == item.size && Pdf.crc32 content == item.checksum do throw damaged
  return content

end Store.Zip
