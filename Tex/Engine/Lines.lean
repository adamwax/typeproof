import Tex.Engine.Printing

/-!
# Lines of input (§31)

In pdfTeX, each byte of a line is a character. XeTeX's files have an `Encoding`, and what the user types is in UTF-8.
-/

namespace Tex.Engine

open XeTex (Encoding)

/-- Notes how much of an open file the job has used. -/
def noteUse (file : TextFile) : Proc Unit := proc do
  if file.reading > 0 then if let some knowledge := (← env).knowledge? then knowledge.use file.reading file.next

/-- Puts the characters from `i` to `stop` into `buffer` from `k` on, and returns where they end without trailing blanks. That is
`last` if all of them are blanks. -/
@[specialize] private partial def storeCharacters (character : USize → Int32) (i stop : USize) (k last : Int32) :
    Proc Int32 := proc do
  if i < stop then
    let c := character i
    buffer.set k c
    storeCharacters character (i + 1) stop (k + 1) (if c == ' ' then last else k + 1)
  else return last

/-- Puts the characters from `start` to `stop` into `buffer` from `first` on, and sets `last` to their end without trailing
blanks. If there is no room for all of them, that ends the job. -/
@[inline] private def fillBuffer (character : USize → Int32) (start stop : Nat) : Proc Unit := proc do
  let first ← first.get
  let size ← config (·.bufSize)
  let room := (size - 1 - first).toNatClampNeg
  let isTooLong := stop - start > room
  let stop := if isTooLong then start + room else stop
  let full := if isTooLong then size else first + Int32.ofNat (stop - start)
  if start < stop && full > (← maxBufStack.get) then maxBufStack.set full
  last.set (← storeCharacters character start.toUSize stop.toUSize first first)
  if isTooLong then
    loc.set first
    limit.set (size - 2)
    overflow "buffer size" size

/-- Whether all bytes from `i` to before `stop` are ASCII. -/
private def isAscii (bytes : ByteArray) (i stop : Nat) : Bool :=
  if i < stop then bytes.get! i < 128 && isAscii bytes (i + 1) stop else true

/-- XeTeX's warning about bytes that are not UTF-8. -/
private def warnMistake : Proc Unit := proc do
  beginDiagnostic
  printNl "Invalid UTF-8 byte or sequence"
  if (← name.get) == 0 then print " in terminal input"
  else
    print " at line "
    printInt (← line.get)
  print " replaced by U+FFFD."
  endDiagnostic false

/-- Notes for each character of a line, and for the end after them, at which byte it starts, as far as that can be told from its size
in UTF-8. -/
private def noteColumns (characters : Array UInt32) : Proc Unit := proc do
  let mut k ← first.get
  let mut column := 0
  for c in characters do
    columns.set k column
    k := k + 1
    column := column + (← poolSizeOf ⟨c⟩)
  columns.set k column

/-- §31. Copies the line between two positions of a text into `buffer` from `first` on, and sets `last` to its end without
trailing blanks. -/
def storeLine (bytes : ByteArray) (start stop : Nat) (encoding : Encoding := .utf8) : Proc Unit := proc do
  let isWide ← isXeTeX.get
  if isWide && (encoding matches .utf16 _ || !isAscii bytes start stop) then
    let { characters, mistakes } := encoding.line bytes start stop
    for _ in [0:mistakes] do warnMistake
    let characters := XeTex.normalize (← xeTeXInputNormalization.get) characters
    fillBuffer (fun i => ⟨characters[i.toNat]!⟩) 0 characters.size
    if ← marksSources.get then noteColumns characters
  else
    fillBuffer (fun i => ⟨(bytes.get! i.toNat).toUInt32⟩) start stop
    if isWide && (← marksSources.get) then
      let first ← first.get
      for i in upTo 0 (Int32.ofNat (stop - start)) do columns.set (first + i) i

/-- §31. Reads the next line of an open file, or returns `false` at its end. -/
def inputLn (files : IO.Ref (Array TextFile)) (k : Nat) : Proc Bool := proc do
  let { bytes, encoding, next := start, source, .. } := (← files.get)[k]!
  if start >= bytes.size then
    -- One more than there are says that the job has seen the end.
    files.modify (·.modify k ({ · with next := bytes.size + 1 }))
    last.set (← first.get)
    return false
  let (stop, next) := encoding.lineLimits bytes start
  files.modify (·.modify k ({ · with start, next }))
  curSource.set (if source == 0 || source == ownSource then source else source + Int32.ofNat start)
  storeLine bytes start stop encoding
  return true

end Tex.Engine
