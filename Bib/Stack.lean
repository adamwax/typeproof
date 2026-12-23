import Bib.Table

/-!
# The stack of literals (§290–§315)

The functions of a style take what they need from a stack, and leave their results on it.
-/

namespace Bib

/-! ## Messages -/

/-- §148. Says which line of the style file has been read last. -/
def printStylePlace : BibM Unit := do
  let { name, lineNumber, .. } := (← get).style?.getD default
  print [s!"--line {lineNumber} of file ", name, "\n"]

/-- Ends a message about a function with the entry that it is executed for. -/
private def printEntry : BibM Unit := do
  let { entry?, entries, .. } ← get
  if let some entry := entry? then print [" for entry ", (entries[entry]?.getD default).key]
  print ["\n"]

/-- §293. Reports an error in a function. -/
def executionError (message : List ByteArray) : BibM Unit := do
  print message
  printEntry
  print ["while executing-"]
  printStylePlace
  markError

/-- §294 -/
def executionWarning (message : List ByteArray) : BibM Unit := do
  print message
  printEntry
  print ["while executing"]
  printStylePlace
  markWarning

/-- §295. Reports that a function needs an entry where there is none. -/
def noEntryError : BibM Unit :=
  executionError ["You can't mess with entries here"]

/-- §368. Warns of a text whose braces do not match, as often as that has been found. -/
def reportMismatches (text : ByteArray) (count : Nat) : BibM Unit := do
  for _ in [0:count] do executionWarning ["Warning--\"", text, "\" isn't a brace-balanced string"]

/-! ## Literals -/

@[noinline] private def State.push (state : State) (literal : Literal) : State :=
  { state with stack := state.stack.push literal }

@[noinline] private def State.pop (state : State) (strings characters : Nat) : State :=
  { state with
    stack := state.stack.pop
    stringCount := state.stringCount - strings
    characterCount := state.characterCount - characters }

/-- §307. Puts a literal on the stack. -/
def push (literal : Literal) : BibM Unit := do
  if let .string text true := literal then countString text
  let size := (← get).room.stack
  if (← get).stack.size == size then
    logGrowth "lit_stack" 4 (size + 50) size
    logGrowth "lit_stk_type" 1 (size + 50) size
    modify ({ · with room.stack := size + 50 })
  modify (·.push literal)

def pushInteger (value : Int32) : BibM Unit := push (.integer value)
def pushBool (value : Bool) : BibM Unit := push (.integer (if value then 1 else 0))
/-- Puts a string on the stack that has just been made. -/
def pushNew (text : ByteArray) : BibM Unit := push (.string text (isNew := true))
/-- Puts a string on the stack that the hash table has. -/
def pushKnown (text : ByteArray) : BibM Unit := push (.string text (isNew := false))

/-- §309. Takes a literal from the stack. -/
def pop : BibM Literal := do
  let some literal := (← get).stack.back?
    | executionError ["You can't pop an empty literal stack"]
      return .nothing
  let (strings, characters) := if let .string text true := literal then (1, text.size) else (0, 0)
  modify (·.pop strings characters)
  return literal

/-- §311 -/
def describe : Literal → BibM (List ByteArray)
  | .integer value => return [toString value, " is an integer literal"]
  | .string text _ => return ["\"", text, "\" is a string literal"]
  | .function location => return ["`", ← textAt location, "' is a function literal"]
  | .missing field => return ["`", field, "' is a missing field"]
  | .nothing => confusion "Illegal literal type"

/-- §312. Reports that a literal is not what a function needs. An empty stack has been reported before. -/
def wrongLiteral (literal : Literal) (needed : String) : BibM Unit := do
  unless literal matches .nothing do executionError ((← describe literal) ++ [s!", not {needed},".toUTF8])

/-- §313, §314. Takes a literal from the stack, and shows it. -/
def popAndPrint : BibM Unit := do
  let text ← match ← pop with
    | .integer value => pure (toString value).toUTF8
    | .string text _ => pure text
    | .function location => textAt location
    | .missing field => pure field
    | .nothing => pure "Empty literal".toUTF8
  print [text, "\n"]

/-- §315 -/
def popAndPrintAll : BibM Unit := do
  while !(← get).stack.isEmpty do popAndPrint

end Bib
