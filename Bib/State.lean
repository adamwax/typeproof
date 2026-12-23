import Bib.Characters
import Tex.Files

/-!
# The state of a run

BibTeX reads the auxiliary files of a LaTeX job, runs a style file, reads databases when the style file says so, and
writes a reference list. This is a port of `bibtex.web` with the changes that TeX Live makes to it (`bibtex.ch`).
-/

namespace Bib

/-! ## Capacities (§14, §15) -/

/-- The most strings that there can be. TeX Live's configuration sets it, like the next four. -/
def maxStrings : Nat := 200000
def hashSize : Nat := 200000
/-- The smallest prime number that is at least 85% of `hashSize`. -/
def hashPrime : Nat := 170003
/-- The most characters in a string variable of an entry. -/
def entryStringSize : Nat := 500
/-- The most characters in a global string variable. -/
def globalStringSize : Nat := 200000
/-- Lines of the reference list are broken where they get longer than this. -/
def maxPrintLine : Nat := 79
/-- The earliest place to break a line. -/
def minPrintLine : Nat := 3
/-- The most auxiliary files that can be open at once. -/
def maxOpenAuxFiles : Nat := 20

/-- The capacities that grow when they are used up. TeX Live says so in the log, and it is the only place where they
show. -/
structure Room where
  buffer : Nat := 20000
  pool : Nat := 65000
  databases : Nat := 20
  cites : Nat := 750
  fields : Nat := 5000
  definitions : Nat := 3000
  globalStrings : Nat := 10
  stack : Nat := 50

/-! ## Files -/

/-- A text file, and the position from which it has not been read. -/
structure Source where
  /-- What messages call the file. -/
  name : ByteArray
  bytes : ByteArray
  next : Nat := 0
  /-- The number of the last line that was read. -/
  lineNumber : Nat := 0
deriving Inhabited

/-- §41, §80. The line that is being scanned. -/
structure Line where
  /-- Has the line in its first `last` bytes. After them is what is left of longer lines from before. -/
  buffer : ByteArray := .empty
  last : Nat := 0
  /-- Where the current token starts (`buf_ptr1`). -/
  start : Nat := 0
  /-- Where the current token ends (`buf_ptr2`). The character here is the next one to scan. -/
  next : Nat := 0

/-! ## The hash table (§64, §156) -/

/-- §64. What a string is used for. -/
inductive Ilk where
  | text | integer | auxCommand | auxFile | styleCommand | styleFile | databaseFile | extension | area | cite
  | lowerCite | function | databaseCommand | macro | controlSequence
deriving BEq

/-- §333. The functions that styles are made from. -/
inductive BuiltIn where
  | equals | greaterThan | lessThan | plus | minus | concatenate | gets | addPeriod | callType | changeCase | chrToInt
  | cite | duplicate | empty | formatName | if | intToChr | intToStr | missing | newline | numNames | pop | preamble
  | purify | quote | skip | stack | substring | swap | textLength | textPrefix | top | type | warning | while | width
  | write
deriving BEq

/-- §156. What a function does when it is executed. Fields and variables are functions, too. -/
inductive Function where
  | builtIn (function : BuiltIn)
  /-- A function that the style defines, and where its definition starts. -/
  | wizardDefined (start : Nat)
  | integerLiteral (value : Int32)
  | stringLiteral
  /-- The numbers say which field or variable it is, among those of the same kind. -/
  | field (number : Nat)
  | entryInteger (number : Nat)
  | entryString (number : Nat)
  | globalInteger (number : Nat)
  | globalString (number : Nat)

/-- What the hash table knows about a string, apart from what it is used for. -/
inductive Meaning where
  | nothing
  | function (function : Function)
  | macro (definition : ByteArray)
  /-- A cite key, and the number of its entry. -/
  | cite (entry : Nat)
  /-- A cite key in lower case, and the location of the key itself. -/
  | lowerCite (location : Nat)

/-- §65. A location of the hash table. -/
structure Cell where
  isUsed : Bool := false
  text : ByteArray := .empty
  ilk : Ilk := .text
  meaning : Meaning := .nothing
  /-- The next location of the same list, or 0 at its end. -/
  next : Nat := 0
deriving Inhabited

/-- §160. A step in the definition of a function. The numbers are locations of the hash table. -/
inductive Step where
  | execute (function : Nat)
  /-- Puts the function on the stack. -/
  | quote (function : Nat)
  | finish
deriving Inhabited

/-! ## Entries (§129, §161, §219) -/

inductive EntryType where
  /-- No entry with this key has been found. -/
  | unknown
  /-- The style has no function for this type. -/
  | undefined
  /-- The location of the style's function for this type. -/
  | defined (location : Nat)

/-- An entry of the reference list. -/
structure Entry where
  key : ByteArray
  type : EntryType := .unknown
  /-- The value of each field, or `none` if it is missing. -/
  fields : Array (Option ByteArray)
  integers : Array Int32 := #[]
  strings : Array ByteArray := #[]
  /-- How many entries refer to this one, if nothing cites it. -/
  references : Nat := 0
deriving Inhabited

/-- §384. Where a name in a list ends. -/
structure NameEnd where
  /-- The position after the `and` that follows the name, or the end of the list. -/
  next : Nat
  /-- How many groups are open there. -/
  level : Nat
  /-- How many braces were found not to match. -/
  mismatches : Nat

/-- §291. A literal on the stack. -/
inductive Literal where
  | integer (value : Int32)
  /-- `isNew` tells whether the string has been made since the current command of the style file began. Such a string takes
  up room in the string pool for as long as it is on the stack. -/
  | string (text : ByteArray) (isNew : Bool)
  /-- The location of a function in the hash table. -/
  | function (location : Nat)
  /-- Stands for the value of a field that is missing. -/
  | missing (field : ByteArray)
  /-- What comes from an empty stack. -/
  | nothing
deriving Inhabited

/-! ## The state -/

/-- §18. How bad the run has been so far. -/
inductive History where
  | spotless | warning | error | fatal

structure State where
  -- What has been written (§3, §104, §290)
  log : ByteArray := .empty
  /-- Text for the terminal that has not been shown, because its line is not complete. -/
  terminal : ByteArray := .empty
  referenceList : ByteArray := .empty
  /-- The line of the reference list that is being put together. -/
  outputLine : ByteArray := .empty
  history : History := .spotless
  /-- The number of errors, or of warnings if there are no errors. -/
  messageCount : Nat := 0
  room : Room := {}
  -- The string pool and the hash table (§48, §65). A string is known by its bytes, so only their number is kept.
  /-- One more than the number of strings. -/
  stringCount : Nat := 1
  characterCount : Nat := 0
  table : Array Cell := .replicate (hashSize + 1) {}
  /-- No location from here on is free. -/
  freeBelow : Nat := hashSize + 1
  line : Line := {}
  -- What the auxiliary files ask for (§117, §124, §129)
  hasCitations : Bool := false
  hasDatabases : Bool := false
  hasStyle : Bool := false
  databases : Array Source := #[]
  style? : Option Source := none
  entries : Array Entry := #[]
  /-- Whether the reference list is to have every entry of the databases. -/
  allEntries : Bool := false
  /-- The number of entries that were cited before that was asked for. -/
  citedBefore : Nat := 0
  -- What the style file defines (§161, §163, §331)
  definitions : Array Step := #[]
  definitionSize : Nat := 0
  implicitFunctions : Nat := 0
  fieldCount : Nat := 0
  entryIntegerCount : Nat := 0
  entryStringCount : Nat := 0
  globalIntegers : Array Int32 := #[]
  /-- Each value, and whether it takes up room in the string pool whenever it is put on the stack. -/
  globalStrings : Array (ByteArray × Bool) := #[]
  hasEntryCommand : Bool := false
  hasReadCommand : Bool := false
  /-- The location of the function for entries of undefined types, if the style has one. -/
  defaultType? : Option Nat := none
  -- What the databases contain (§219, §337)
  /-- The keys that are cited, and whether each has been found, if all entries are used. -/
  citedKeys : Array ByteArray := #[]
  foundKeys : Array Bool := #[]
  /-- The number of entries so far. If all entries are used, they take the places of those cited after that was asked. -/
  entryCount : Nat := 0
  /-- The number of entries that the style can work with. The log says how many there are at the end. -/
  citeCount : Nat := 0
  /-- The number of the database that is being read. -/
  database : Nat := 0
  /-- Whether the databases are being read, or a fatal error has ended that. -/
  isReading : Bool := false
  preambles : Array ByteArray := #[]
  -- Execution (§290, §344)
  /-- The entries in the order in which the style wants them. -/
  sorted : Array Nat := #[]
  /-- The entry that functions are executed for, if they can use one. -/
  entry? : Option Nat := none
  stack : Array Literal := #[]
  /-- How often each function in `BuiltIn` has been executed. -/
  executionCounts : Array Nat := #[]
  /-- §365. Whether the last text whose case was changed ended after a colon. The next one can depend on it. -/
  isAfterColon : Bool := false
  /-- The last list of names, and where each of them ends. Styles ask for one name after the other. -/
  names : ByteArray := .empty
  nameEnds : Array NameEnd := #[]
  /-- §344. The character before each part of a name that was split. After a mistake in the name, one of the characters is
  left from an earlier name. -/
  separators : Array UInt8 := #[]

/-- Why the program leaves what it is doing. These are its `return`s after an error and its `goto`s. -/
inductive Stop where
  /-- §111, §149, §221. An error was found, and what is left of the command or entry is skipped. -/
  | skip
  /-- §149. The style file has ended within a command with an error. -/
  | styleEnd
  /-- §44. The run is over (`close_up_shop`). -/
  | fatal
deriving Inhabited

/-- What the program has from outside. -/
structure Env where
  /-- Finds databases and styles. -/
  files : Tex.FileAccess
  /-- Reads a file that LaTeX wrote. -/
  readWritten : String → IO (Option ByteArray)
  /-- Shows text on the terminal. -/
  display : ByteArray → BaseIO Unit
  /-- An entry is included if this many of those that are cited refer to it. -/
  minCrossrefs : Nat := 2

/-- What a part of the program does. If it changes the state for every function that a style executes, that change is a
`@[noinline]` function of its own. The compiler then makes it in place, and does not count a reference to each part of the
state. -/
abbrev BibM := ReaderT Env (ExceptT Stop (StateRefT State BaseIO))

/-! ## Messages (§3, §18, §44–§46, §51) -/

/-- Writes to the log only. -/
def log (pieces : List ByteArray) : BibM Unit :=
  modify fun state => { state with log := pieces.foldl (· ++ ·) state.log }

/-- Writes to the log and the terminal. -/
def print (pieces : List ByteArray) : BibM Unit := do
  log pieces
  modify fun state => { state with terminal := pieces.foldl (· ++ ·) state.terminal }
  let text := (← get).terminal
  if text.size > 0 && text.get! (text.size - 1) == '\n' then
    modify ({ · with terminal := .empty })
    (← read).display text

/-- §18 -/
def markWarning : BibM Unit :=
  modify fun state => match state.history with
    | .spotless => { state with history := .warning, messageCount := 1 }
    | .warning => { state with messageCount := state.messageCount + 1 }
    | _ => state

/-- §18 -/
def markError : BibM Unit :=
  modify fun state => match state.history with
    | .spotless | .warning => { state with history := .error, messageCount := 1 }
    | _ => { state with messageCount := state.messageCount + 1 }

/-- §18, §44. Ends the run. -/
def fail {α : Type} : BibM α := do
  modify ({ · with history := .fatal })
  throw .fatal

/-- §44 -/
def overflow {α : Type} (what : String) (capacity : Nat) : BibM α := do
  print ["Sorry---you've exceeded BibTeX's ", s!"{what} {capacity}\n"]
  fail

/-- §45. Reports that something is wrong with the program. -/
def confusion {α : Type} (what : String) : BibM α := do
  print [what, "---this can't happen\n*Please notify the BibTeX maintainer*\n"]
  fail

/-- Says that an array has grown. -/
def logGrowth (array : String) (elementSize size oldSize : Nat) : BibM Unit :=
  log [s!"Reallocated {array} (elt_size={elementSize}) to {size} items from {oldSize}.\n"]

/-- §46. Makes the buffers longer. -/
def growBuffers : BibM Unit := do
  let oldSize := (← get).room.buffer
  let size := oldSize + 20000
  for (array, elementSize) in [("buffer", 1), ("sv_buffer", 1), ("ex_buf", 1), ("out_buf", 1), ("name_tok", 4),
      ("name_sep_char", 1)] do
    logGrowth array elementSize size oldSize
  modify fun state => { state with room.buffer := size }

/-- §320. Makes the buffers longer if a text of this size does not fit into one. -/
def reserveBuffer (size : Nat) : BibM Unit := do
  if size > (← get).room.buffer then growBuffers

def modifyEntry (number : Nat) (change : Entry → Entry) : BibM Unit :=
  modify fun state => { state with entries := state.entries.modify number change }

end Bib
