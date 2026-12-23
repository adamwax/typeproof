import Index.Transcript

/-!
# Reading files character by character
-/

namespace Index

open scoped Bib

/-- A file that is being read. -/
structure Source where
  /-- What messages call the file. -/
  name : ByteArray
  bytes : ByteArray
  next : Nat := 0
  /-- The number of lines that have been read to their end. -/
  lines : Nat := 0

/-- A file with this content, in which a carriage return before the end of a line does not count. -/
def Source.of (name : String) (bytes : ByteArray) : Source :=
  let (kept, isHeld) := bytes.foldl (init := (ByteArray.emptyWithCapacity bytes.size, false)) fun (kept, isHeld) c =>
    let kept := if isHeld && c != '\n' then kept.push '\r' else kept
    if c == '\r' then (kept, true) else (kept.push c, false)
  { name, bytes := if isHeld then kept.push '\r' else kept }

def isBlank (c : UInt8) : Bool := c == ' ' || c == '\t'
def isSpace (c : UInt8) : Bool := isBlank c || c == '\n'

abbrev ReadM := StateT Source IndexM

/-- The next character, if the file has one. -/
def peek : ReadM (Option UInt8) := do
  let { bytes, next, .. } ← get
  return bytes[next]?

def isNext (c : UInt8) : ReadM Bool := return (← peek) == some c

/-- Passes over the next character. -/
def advance : ReadM Unit :=
  modify fun source =>
    let isLineEnd := source.bytes[source.next]? == some '\n'.toUInt8
    { source with next := source.next + 1, lines := if isLineEnd then source.lines + 1 else source.lines }

/-- Reads the next character, if the file has one. -/
def take : ReadM (Option UInt8) := peek <* advance

/-- Reads a character after one that takes away its meaning. If it is the end of a line, the number of lines stays the same. -/
def takeEscaped : ReadM (Option UInt8) := peek <* modify fun source => { source with next := source.next + 1 }

/-- Reads characters for as long as they satisfy a condition. -/
partial def readWhile (condition : UInt8 → Bool) : ReadM ByteArray := do
  let start := (← get).next
  while (← peek).any condition do advance
  let { bytes, next, .. } ← get
  return bytes.extract start next

/-- A text up to its first null character. makeindex is written in C, where a text ends there. -/
def untilNull (text : ByteArray) : ByteArray := text.extract 0 (Bib.skipWhile text (· != 0) text.size 0)

/-- Passes over the rest of the line. The end of the file counts as the end of a line. -/
def skipLine : ReadM Unit := do
  discard <| readWhile (· != '\n')
  modify fun source => { source with next := source.next + 1, lines := source.lines + 1 }

end Index
