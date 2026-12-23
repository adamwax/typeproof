import Font.Type1.Cipher
import Pdf.Fax
import Pdf.Jpeg
import Ps.Machine
import Ps.Scanner

/-! Reading the files that a program can reach: itself, and what filters make of it or of its strings. -/

namespace Ps

open Pdf.Syntax (byteAt)
open Pdf.Filter (Decoded)

/-- How a value is run, for operators that have to run some. -/
abbrev Run := Value → M Unit

def fileAt (number : Nat) : M File := fun s => .ok (s.files.getD number { isOpen := false }) s

@[inline] def updateFile (number : Nat) (change : File → File) : M Unit :=
  modify fun s => { s with files := s.files.modify number change }

def newFile (file : File) : M Nat := do
  buffer (file.data.size + 64)
  modifyGet fun s => (s.files.size, { s with files := s.files.push file })

/-! ## Decoding -/

/-- The byte after the end of a JPEG file that starts at `position`. -/
partial def jpegEnd (data : ByteArray) (position : Nat) : Nat :=
  if position + 1 ≥ data.size then data.size
  else if byteAt data position != 0xff then jpegEnd data (position + 1)
  else
    let marker := byteAt data (position + 1)
    if marker == 0xd9 then position + 2
    else if marker == 0xff then jpegEnd data (position + 1)
    else if marker ≤ 1 || (0xd0 ≤ marker && marker ≤ 0xd8) then jpegEnd data (position + 2)
    else jpegEnd data (position + 2 + max 2 (Pdf.word16 data (position + 2)))

/-- Reads up to so many occurrences of a mark, or up to so many bytes if there is no mark. With none asked for, it stops
before the first one, which it still passes over. -/
partial def subFile (data mark : ByteArray) (count start : Nat) : Decoded :=
  if mark.isEmpty then
    let stop := if count == 0 then data.size else min data.size (start + count)
    { out := data.extract start stop, next := stop }
  else find start count
where
  isHere (position : Nat) : Bool := mark.size.all fun index _ => byteAt data (position + index) == byteAt mark index
  find (position left : Nat) : Decoded :=
    if position + mark.size > data.size then { out := data.extract start data.size, next := data.size }
    else if isHere position then
      if left ≤ 1 then
        let stop := position + mark.size
        { out := data.extract start (if count == 0 then position else stop), next := stop }
      else find (position + mark.size) (left - 1)
    else find (position + 1) left

def parameter? (parameters : Option Nat) (name : String) : M (Option Value) := do
  let some block := parameters | return none
  entry? block name

def natParameter (parameters : Option Nat) (name : String) (usual : Nat) : M Nat := do
  match ← parameter? parameters name with
  | some (.int value) => return value.toNat
  | _ => return usual

/-- Undoes a filter from `start` on. -/
def decode (name : String) (parameters : Option Nat) (data : ByteArray) (start : Nat) : M Decoded := do
  let natural (key : String) (usual : Nat) : M Nat := natParameter parameters key usual
  match name with
  | "ASCIIHexDecode" =>
    let (out, next) := Pdf.Syntax.hexString data start
    return { out, next }
  | "ASCII85Decode" =>
    let begin_ := Pdf.Syntax.skipWhile isSpace data start
    return Pdf.Filter.ascii85From data (if Pdf.Syntax.startsWith data begin_ "<~" then begin_ + 2 else begin_)
  | "RunLengthDecode" => return Pdf.Filter.runLengthFrom data start
  | "LZWDecode" | "FlateDecode" =>
    let decoded : Decoded ←
      if name == "LZWDecode" then pure (Pdf.Filter.lzwFrom data start (← natural "EarlyChange" 1))
      else
        let first := byteAt data start
        let hasHeader := first &&& 15 == 8 && (first.toNat * 256 + (byteAt data (start + 1)).toNat) % 31 == 0
        let progress := Pdf.Flate.inflateFrom data (if hasHeader then start + 2 else start)
        pure {
          out := progress.out
          next := match progress.result with
            | .ok bits => min data.size ((bits + 7) / 8 + (if hasHeader then 4 else 0))
            | .error _ => data.size }
    let undo : Pdf.Filter.Parameters := {
      predictor := ← natural "Predictor" 1, colors := ← natural "Colors" 1
      bits := ← natural "BitsPerComponent" 8, columns := ← natural "Columns" 1 }
    return { decoded with out := undo.undo decoded.out }
  | "DCTDecode" =>
    let stop := jpegEnd data start
    let transform ← parameter? parameters "ColorTransform"
    let transform := match transform with | some (.int value) => some value.toNat | _ => none
    match Pdf.Jpeg.decode (data.extract start stop) transform with
    | .ok samples => return { out := samples.data, next := stop }
    | .error _ => fail "ioerror"
  | "CCITTFaxDecode" =>
    let isTrue (key : String) (usual : Bool) : M Bool := do
      match ← parameter? parameters key with
      | some (.bool value) => return value
      | _ => return usual
    let mixture := match ← parameter? parameters "K" with | some (.int value) => value | _ => 0
    let most := (← get).memory.most / 4
    let (out, next) := Pdf.Fax.decode data start {
      mixture, columns := ← natural "Columns" 1728, rows := ← natural "Rows" 0, isAligned := ← isTrue "EncodedByteAlign" false
      hasEnd := ← isTrue "EndOfBlock" true, isBlackOne := ← isTrue "BlackIs1" false } most
    if out.size ≥ most then throw (.refuse needsTooMuch)
    return { out, next }
  | "SubFileDecode" =>
    let mark ← match ← parameter? parameters "EODString" with
      | some (.string span _) => bytesOf span
      | _ => pure .empty
    return subFile data mark (← natural "EODCount" 0) start
  | _ => return { out := data.extract start data.size, next := data.size }

/-! ## Getting more bytes -/

/-- How many bytes of a cipher are read at once at first. Each time more are needed, twice as many are. -/
def firstChunk : Nat := 4096

/-- Goes on with the cipher of a font program, returning the plain bytes, the next key, and where it stopped reading. -/
def decipher (data : ByteArray) (position count : Nat) (key : UInt16) (isHexadecimal : Bool) : ByteArray × UInt16 × Nat :=
  if isHexadecimal then hexadecimal data position count 16 key .empty else binary data position count key .empty
where
  binary (data : ByteArray) (position : Nat) : Nat → UInt16 → ByteArray → ByteArray × UInt16 × Nat
    | 0, key, out => (out, key, position)
    | count + 1, key, out =>
      if h : position < data.size then
        let byte := data[position]
        binary data (position + 1) count (Font.Type1.Cipher.nextKey key byte) (out.push (Font.Type1.Cipher.mask key byte))
      else (out, key, position)
  /-- `high` is the first digit of a pair, or 16. Anything but digits and white space ends the cipher. -/
  hexadecimal (data : ByteArray) (position count : Nat) (high : UInt8) (key : UInt16) (out : ByteArray) :
      ByteArray × UInt16 × Nat :=
    if h : position < data.size ∧ out.size < count then
      let byte := data[position]
      match Pdf.Syntax.hexValue? byte with
      | some digit =>
        if high == 16 then hexadecimal data (position + 1) count digit key out
        else
          let byte := high * 16 + digit
          hexadecimal data (position + 1) count 16 (Font.Type1.Cipher.nextKey key byte) (out.push (Font.Type1.Cipher.mask key byte))
      | none => if isSpace byte then hexadecimal data (position + 1) count high key out else (out, key, position)
    else (out, key, position)
  termination_by data.size - position

mutual

/-- Gets more bytes for a file, and says whether there were any. -/
partial def fill (run : Run) (number : Nat) : M Bool := do
  let file ← fileAt number
  if !file.isOpen then return false
  match file.source with
  | .none => return false
  | .cipher under start key isHexadecimal =>
    let outer ← fileAt under
    let (more, key, next) := decipher outer.data outer.position (max firstChunk file.data.size) key isHexadecimal
    spend (more.size / 16)
    if more.isEmpty then
      if ← fill run under then fill run number
      else
        updateFile number fun file => { file with source := .cipher under start key isHexadecimal }
        return false
    else
      buffer more.size
      updateFile under fun file => { file with position := next }
      modify fun s => { s with files := s.files.modify number fun file =>
        { file with data := file.data ++ more, source := .cipher under start key isHexadecimal } }
      return true
  | .filter name parameters under =>
    updateFile number fun file => { file with source := .none }
    let decoded ← match under with
      | .file source _ =>
        fillAll run source
        let outer ← fileAt source
        if !outer.isOpen then fail "ioerror"
        let decoded ← decode name parameters outer.data outer.position
        updateFile source fun file => { file with position := decoded.next }
        pure decoded
      | under => decode name parameters (← drain run under) 0
    spend (decoded.out.size / 16)
    buffer decoded.out.size
    updateFile number fun file => { file with data := decoded.out, position := 0 }
    return !decoded.out.isEmpty

partial def fillAll (run : Run) (number : Nat) : M Unit := do
  if ← fill run number then fillAll run number

/-- Everything that a data source still has to give. -/
partial def drain (run : Run) (source : Value) : M ByteArray := do
  match source with
  | .file number _ =>
    fillAll run number
    let { data, position, .. } ← fileAt number
    updateFile number fun file => { file with position := data.size }
    return data.extract position data.size
  | .string span _ => bytesOf span
  | .array .. =>
    let mut out := ByteArray.empty
    repeat
      run source
      let piece ← bytesOf (← popString)
      if piece.isEmpty then break
      spend (piece.size / 16 + 1)
      if out.size + piece.size > (← get).memory.most / 4 then throw (.refuse needsTooMuch)
      out := out ++ piece
    return out
  | _ => fail "typecheck"

end

/-- Where the encrypted part of a font has been read to, counted in the file that it is in. -/
def cipherPosition (data : ByteArray) (start count : Nat) (isHexadecimal : Bool) : Nat :=
  if isHexadecimal then go start (2 * count) else start + count
where
  go (position left : Nat) : Nat :=
    if h : position < data.size ∧ 0 < left then
      go (position + 1) (if (Pdf.Syntax.hexValue? data[position]).isSome then left - 1 else left)
    else position
  termination_by data.size - position

def closeFile (number : Nat) : M Unit := do
  let file ← fileAt number
  if file.isOpen then
    if let .cipher under start _ isHexadecimal := file.source then
      updateFile under fun outer =>
        { outer with position := cipherPosition outer.data start file.position isHexadecimal }
    modify fun s => s.withMemory fun m => { m with buffered := m.buffered - file.data.size }
    updateFile number fun _ => { isOpen := false }

/-- Opens the encrypted part of a font, which begins where a file is now. -/
def openCipher (run : Run) (under : Nat) : M Nat := do
  let isBlank (byte : UInt8) := byte == 32 || byte == 9 || byte == 10 || byte == 13
  let mut file ← fileAt under
  while file.data.size < file.position + 16 do
    if ← fill run under then file ← fileAt under else break
  let start := Pdf.Syntax.skipWhile isBlank file.data file.position
  let isHexadecimal := (file.data.extract start (start + 4)).data.all fun byte => (Pdf.Syntax.hexValue? byte).isSome
  updateFile under fun file => { file with position := start }
  /- The first four bytes are there to confuse. -/
  newFile { position := 4, source := .cipher under start Font.Type1.Cipher.privateKey isHexadecimal }

/-! ## Reading -/

/-- Makes sure that so many bytes are at hand, if the file has that many. -/
partial def ensure (run : Run) (number count : Nat) : M Unit := do
  let { data, position, .. } ← fileAt number
  if data.size < position + count then
    if ← fill run number then ensure run number count

def hasMore (file : File) : Bool :=
  match file.source with
  | .none => false
  | _ => file.isOpen

/-- A token as a value. -/
inductive Item where
  | done
  | openBrace
  | closeBrace
  | value (value : Value)
deriving Inhabited

/-- Reads the next token of a file. -/
partial def nextItem (run : Run) (number : Nat) : M Item := do
  let file ← fileAt number
  let (token, next) := Scanner.next file.data file.position
  if next ≥ file.data.size && hasMore file then
    if ← fill run number then return ← nextItem run number
  updateFile number fun file => { file with position := next }
  match token with
  | .word start stop => return .value (.name (← internBytes file.data start stop) true)
  | .number value => return .value value
  | .literal start stop => return .value (.name (← internBytes file.data start stop) false)
  | .string bytes => return .value (← newString bytes)
  | .openBrace => return .openBrace
  | .closeBrace => return .closeBrace
  | .done => return .done
  | .immediate start stop =>
    match ← search? ((← internBytes file.data start stop) * 8) with
    | some (_, value) => return .value value
    | none => fail "undefined"
  | .damaged => fail "syntaxerror"

/-- Reads the rest of a procedure whose opening brace has been read. `outer` holds what came before in the ones around it. -/
partial def readProcedure (run : Run) (number : Nat) (items : Array Value := #[]) (outer : List (Array Value) := []) : M Value := do
  match ← nextItem run number with
  | .value value =>
    allocate 8
    readProcedure run number (items.push value) outer
  | .openBrace =>
    allocate 32
    readProcedure run number #[] (items :: outer)
  | .closeBrace =>
    let procedure ← newArray items true
    match outer with
    | [] => return procedure
    | items :: outer => readProcedure run number (items.push procedure) outer
  | .done => fail "syntaxerror"

/-- Reads a whole object, if there is one left. -/
def readObject? (run : Run) (number : Nat) : M (Option Value) := do
  match ← nextItem run number with
  | .value value => return some value
  | .openBrace => return some (← readProcedure run number)
  | .closeBrace => fail "syntaxerror"
  | .done => return none

/-- The number of a file that holds a string for as long as an object is read from it. -/
def scratchFile : Nat := 0

/-- Reads the first object in some bytes, and returns where it ends. -/
def readObjectIn? (data : ByteArray) : M (Option (Value × Nat)) := do
  updateFile scratchFile fun _ => { data }
  let object ← readObject? (fun _ => return) scratchFile
  let { position, .. } ← fileAt scratchFile
  updateFile scratchFile fun _ => {}
  return object.map (·, position)

def readBytes (run : Run) (number count : Nat) : M ByteArray := do
  ensure run number count
  let { data, position, .. } ← fileAt number
  let stop := min data.size (position + count)
  updateFile number fun file => { file with position := stop }
  return data.extract position stop

def readByte? (run : Run) (number : Nat) : M (Option UInt8) := do
  ensure run number 1
  let { data, position, .. } ← fileAt number
  if h : position < data.size then
    updateFile number fun file => { file with position := position + 1 }
    return some data[position]
  else return none

/-- The value of a hexadecimal digit, or 16. -/
@[inline] def hexDigit (byte : UInt8) : UInt8 :=
  if 48 ≤ byte && byte ≤ 57 then byte - 48
  else if 97 ≤ byte && byte ≤ 102 then byte - 87
  else if 65 ≤ byte && byte ≤ 70 then byte - 55
  else 16

/-- Reads so many pairs of hexadecimal digits, passing over everything else, and returns where it stopped. `high` is the
first digit of a pair, or 16. -/
def hexPairs (data : ByteArray) (position count : Nat) (high : UInt8) (out : ByteArray) : ByteArray × UInt8 × Nat :=
  if h : position < data.size then
    if out.size < count then
      let digit := hexDigit data[position]
      if digit == 16 then hexPairs data (position + 1) count high out
      else if high == 16 then hexPairs data (position + 1) count digit out
      else hexPairs data (position + 1) count 16 (out.push (high * 16 + digit))
    else (out, high, position)
  else (out, high, position)
termination_by data.size - position

partial def readHex (run : Run) (number count : Nat) (high : UInt8 := 16) (out : ByteArray := .empty) : M ByteArray := do
  let { data, position, .. } ← fileAt number
  let (out, high, next) := hexPairs data position count high out
  updateFile number fun file => { file with position := next }
  if out.size < count then
    if ← fill run number then return ← readHex run number count high out
  return out

/-- Reads up to the end of a line, which is left out. The second answer is whether there was one. -/
partial def readLine (run : Run) (number : Nat) : M (ByteArray × Bool) := do
  let file ← fileAt number
  let { data, position, .. } := file
  let stop := Pdf.Syntax.skipWhile (fun byte => byte != 10 && byte != 13) data position
  if stop + 1 ≥ data.size && hasMore file then
    if ← fill run number then return ← readLine run number
  let next :=
    if stop ≥ data.size then stop
    else if byteAt data stop == 13 && byteAt data (stop + 1) == 10 then stop + 2
    else stop + 1
  updateFile number fun file => { file with position := next }
  return (data.extract position stop, stop < data.size)

end Ps
