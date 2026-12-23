import Bib.State

/-!
# Reading and scanning lines (§41–§47, §80–§95)

All input is read a line at a time. A scan marks a token in the line, or passes over white space up to one.
-/

namespace Bib

/-- Where the white space starts that ends just before `stop`. -/
def trimWhite (s : ByteArray) : Nat → Nat
  | 0 => 0
  | k + 1 => if isWhite (s.get! k) then trimWhite s k else k + 1

/-- §47. Reads the next line of a file, without the white space at its end. Returns the file as it is after that, or `none`
if it has no more lines. As in TeX Live's version, a carriage return ends a line, too. -/
def readLine (source : Source) : BibM (Option Source) := do
  let { bytes, next, .. } := source
  if next >= bytes.size then
    modify fun state => { state with line.last := 0 }
    return none
  let stop := skipWhile bytes (fun c => c != '\n' && c != '\r') bytes.size next
  while stop - next > (← get).room.buffer do growBuffers
  modify fun state => { state with line.buffer := bytes.copySlice next state.line.buffer 0 (stop - next) }
  modify fun state => { state with line.last := trimWhite state.line.buffer (stop - next) }
  return some { source with next := stop + 1, lineNumber := source.lineNumber + 1 }

/-- The next character to scan (`scan_char`). At the end of the line, it is one from an earlier line. -/
def nextChar : BibM UInt8 := do
  let { buffer, next, .. } := (← get).line
  return if h : next < buffer.size then buffer[next] else 0

def isAtLineEnd : BibM Bool := do
  let { next, last, .. } := (← get).line
  return next == last

/-- Passes over the next character. -/
def advance : BibM Unit :=
  modify fun state => { state with line.next := state.line.next + 1 }

def moveTo (position : Nat) : BibM Unit :=
  modify fun state => { state with line.next := position }

/-- §83–§87. Scans up to a character that ends the token. Returns whether there is one in this line. -/
@[inline] def scanTo (isEnd : UInt8 → Bool) : BibM Bool := do
  let { buffer, last, next := start, .. } := (← get).line
  let next := skipWhile buffer (!isEnd ·) last start
  modify fun state => { state with line.start := start, line.next := next }
  return next < last

def token : BibM ByteArray := do
  let { buffer, start, next, .. } := (← get).line
  return buffer.extract start next

/-- Turns the token to lower case, also where the line may be shown later. -/
def lowerToken : BibM ByteArray := do
  let text := lowerCase (← token)
  modify fun state => { state with line.buffer := text.copySlice 0 state.line.buffer state.line.start text.size }
  return text

/-- §89. What a scan for an identifier found. -/
inductive Identifier where
  | valid
  /-- The next character cannot start one. -/
  | empty
  /-- The next character cannot follow one. -/
  | badEnd

/-- §90. Scans an identifier. Besides white space, only the given characters may follow it. -/
@[inline] def scanIdentifier (canFollow : UInt8 → Bool) : BibM Identifier := do
  let start := (← get).line.next
  if isNumeric (← nextChar) then modify fun state => { state with line.start := start }
  else discard <| scanTo (!isIdChar ·)
  let c ← nextChar
  if (← get).line.next == start then return .empty
  return if isWhite c || (← isAtLineEnd) || canFollow c then .valid else .badEnd

/-- §93. Scans an integer, or returns `none` if there are no digits. -/
def scanInteger : BibM (Option Int32) := do
  let { buffer, last, next := start, .. } := (← get).line
  let isNegative := (← nextChar) == '-'
  let first := if isNegative then start + 1 else start
  let next := skipWhile buffer isNumeric last first
  modify fun state => { state with line.start := start, line.next := next }
  if next == first then return none
  let value := buffer.foldl (start := first) (stop := next) (init := (0 : Int32)) fun value c =>
    value * 10 + .ofNat (c - '0').toNat
  return some (if isNegative then -value else value)

/-- §94. Passes over white space. Returns whether anything follows it in this line. -/
def scanWhite : BibM Bool := do
  let { buffer, last, next, .. } := (← get).line
  let next := skipWhile buffer isWhite last next
  moveTo next
  return next < last

/-- §95. Shows the line, broken in two where the scan is, and counts an error. -/
def printBadLine : BibM Unit := do
  let { buffer, last, next, .. } := (← get).line
  let shown (start stop : Nat) : ByteArray :=
    buffer.foldl (start := start) (stop := min stop buffer.size) (init := .empty) fun text c =>
      text.push (if isWhite c then ' ' else c)
  print [" : ", shown 0 next, "\n : ", "".pushn ' ' next, shown next last, "\n"]
  if skipWhile buffer isWhite next 0 == next then print ["(Error may have been on previous line)\n"]
  markError

/-- §121. The name of a file with its extension, which the name itself can already have. -/
def withExtension (name extension : ByteArray) : ByteArray :=
  if name.extract (name.size - extension.size) name.size == extension then name else name ++ extension

end Bib
