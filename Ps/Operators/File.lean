import Ps.Operators.Control

/-! Operators on files. A program can reach itself, its strings, what filters make of them, and maybe some files to read. -/

namespace Ps

def popFile : M Nat := do
  let .file number _ ← pop | fail "typecheck"
  return number

/-- The file that is being run. -/
def currentFile : M Nat := do
  let some number := (← get).running.back? | fail "invalidfileaccess"
  return number

/-- Opens a file from outside. -/
def openNamed (name : ByteArray) : M Nat := do
  let name := String.fromUTF8Lossy name
  match (← get).around.supplies.files?.map (·[name]?) with
  | some none => throw (.wants (.file name))
  | some (some (some data)) => newFile { data }
  | _ => fail "undefinedfilename"

/-- The filters that read, by their names in PDF, which are PostScript's too. -/
def readers : Array String :=
  #["ASCIIHexDecode", "ASCII85Decode", "RunLengthDecode", "LZWDecode", "FlateDecode", "DCTDecode", "CCITTFaxDecode", "SubFileDecode"]

/-- Opens a filter on what is below its name and parameters on the stack. -/
def openFilter (run : Run) : M Unit := do
  let .name name _ ← pop | fail "typecheck"
  let name ← textOf name
  let parameters ← match ← peek with
    | .dict block => do
      drop
      pure (some block)
    | _ => pure none
  if name == "ReusableStreamDecode" then
    let data ← drain run (← pop)
    push (.file (← newFile { data }) false)
  else if name == "SubFileDecode" && parameters.isNone then
    let mark ← popString
    let count ← popNat
    let block ← newDict
    storeEntry block "EODString" (.string mark false)
    storeEntry block "EODCount" (.int count)
    openReader name (some block) (← pop)
  else if readers.contains name then openReader name parameters (← pop)
  else fail "undefined"
where
  openReader (name : String) (parameters : Option Nat) (under : Value) : M Unit := do
    match under with
    | .file .. | .string .. | .array .. => push (.file (← newFile { source := .filter name parameters under }) false)
    | _ => fail "typecheck"

/-- Reads the first object of a string or a file. -/
def readToken (run : Run) : M Unit := do
  match ← pop with
  | .string span _ =>
    match ← readObjectIn? (← bytesOf span) with
    | none => pushBool false
    | some (value, stop) =>
      push (.string (← span.part (min stop span.length) (span.length - stop)) false)
      push value
      pushBool true
  | .file number _ =>
    match ← readObject? run number with
    | none =>
      closeFile number
      pushBool false
    | some value =>
      push value
      pushBool true
  | _ => fail "typecheck"

/-- Fills a string from a file, and says whether there was enough. -/
def readInto (run : Run) (read : Run → Nat → Nat → M ByteArray) : M Unit := do
  let span ← popString
  let number ← popFile
  if span.length == 0 then fail "rangecheck"
  let bytes ← read run number span.length
  spend (bytes.size / 32)
  setBytes span 0 bytes
  push (.string { span with length := bytes.size } false)
  pushBool (bytes.size == span.length)

def filing : Array Operator := #[
  plain "currentfile" do push (.file (← currentFile) false),
  calling "filter" openFilter,
  calling "token" readToken,
  plain "file" do
    let access ← bytesOf (← popString)
    let name ← bytesOf (← popString)
    let isStandard := ["%stdin", "%stdout", "%stderr", "%lineedit", "%statementedit"].any (·.toUTF8 == name)
    if isStandard then push (.file (← newFile { isOpen := false }) false)
    else if access == "r".toUTF8 then push (.file (← openNamed name) false)
    else fail "invalidfileaccess",
  plain "closefile" do closeFile (← popFile),
  calling "read" fun run => do
    match ← readByte? run (← popFile) with
    | some byte =>
      push (.int byte.toNat)
      pushBool true
    | none => pushBool false,
  calling "readstring" (readInto · readBytes),
  calling "readhexstring" (readInto · fun run number count => readHex run number count),
  calling "readline" fun run => do
    let span ← popString
    let (line, hasEnd) ← readLine run (← popFile)
    if line.size > span.length then fail "rangecheck"
    setBytes span 0 line
    push (.string { span with length := line.size } false)
    pushBool hasEnd,
  plain "bytesavailable" do
    let { data, position, isOpen, .. } ← fileAt (← popFile)
    pushInt (if isOpen then (data.size - position : Nat) else -1),
  calling "flushfile" fun run => do
    let number ← popFile
    fillAll run number
    updateFile number fun file => { file with position := file.data.size },
  plain "resetfile" (discard popFile),
  plain "status" do
    match ← pop with
    | .file number _ => pushBool (← fileAt number).isOpen
    | .string .. => pushBool false
    | _ => fail "typecheck",
  plain "fileposition" do pushInt (← fileAt (← popFile)).position,
  calling "setfileposition" fun run => do
    let position ← popNat
    let number ← popFile
    fillAll run number
    updateFile number fun file => { file with position := min position file.data.size },
  plain "write" do
    discard popInt
    discard popFile,
  plain "writestring" do
    discard popString
    discard popFile,
  plain "writehexstring" do
    discard popString
    discard popFile,
  calling "run" fun run => do run (.file (← openNamed (← bytesOf (← popString))) true),
  plain "deletefile" (fail "undefinedfilename"),
  plain "renamefile" (fail "undefinedfilename"),
  plain "filenameforall" (drop 3)]

end Ps
