import Bib.State

/-!
# The hash table (§48–§79)

The table has a list for each hash code, and lists can share locations. Finding out how full the table is does not take
such lists, but one of BibTeX's warnings depends on where they end (`Bib.Database.macroValue`).
-/

namespace Bib

/-- §53. Makes the string pool longer if this many more characters do not fit. -/
partial def reserveCharacters (count : Nat) : BibM Unit := do
  let { characterCount, room := { pool, .. }, .. } ← get
  if characterCount + count > pool then
    let size := pool + 65000
    logGrowth "str_pool" 1 size pool
    modify fun state => { state with room.pool := size }
    reserveCharacters count

@[noinline] private def State.addString (state : State) (size : Nat) : State :=
  { state with stringCount := state.stringCount + 1, characterCount := state.characterCount + size }

/-- §54. Counts a string that is put into the string pool. -/
def countString (text : ByteArray) : BibM Unit := do
  reserveCharacters text.size
  if (← get).stringCount == maxStrings then overflow "number of strings" maxStrings
  modify (·.addString text.size)

/-- §69 -/
private def hashCode (text : ByteArray) : Nat :=
  text.foldl (init := 0) fun code c => (2 * code + c.toNat) % hashPrime

/-- What a search of the hash table ends with. -/
structure Search where
  /-- The location of the string, or the end of the list that it is not in. -/
  location : Nat
  isFound : Bool
  /-- Whether the table has the string for a different use. -/
  isKnown : Bool
deriving Inhabited

private partial def searchList (table : Array Cell) (text : ByteArray) (ilk : Ilk) (location : Nat) (isKnown : Bool) :
    Search :=
  let cell := table[location]!
  let isSame := cell.isUsed && cell.text == text
  if isSame && cell.ilk == ilk then { location, isFound := true, isKnown }
  else if cell.next == 0 then { location, isFound := false, isKnown := isKnown || isSame }
  else searchList table text ilk cell.next (isKnown || isSame)

/-- §68. Looks for a string with this use. -/
def search (text : ByteArray) (ilk : Ilk) : BibM Search :=
  return searchList (← get).table text ilk (hashCode text + 1) false

/-- The location of a string with this use, if the table has it. -/
def find? (text : ByteArray) (ilk : Ilk) : BibM (Option Nat) := do
  let found ← search text ilk
  return if found.isFound then some found.location else none

/-- §71. The last location that is free. -/
private partial def takeFree : BibM Nat := do
  let location := (← get).freeBelow
  if location == 1 then overflow "hash size" hashSize
  let location := location - 1
  modify fun state => { state with freeBelow := location }
  if (← get).table[location]!.isUsed then takeFree else return location

/-- §68. The location of a string with this use, and whether it is new. It is put into the table if it is not there. -/
def insert (text : ByteArray) (ilk : Ilk) : BibM (Nat × Bool) := do
  let { location := last, isFound, isKnown } ← search text ilk
  if isFound then return (last, false)
  let mut location := last
  if (← get).table[last]!.isUsed then
    location ← takeFree
    modify fun state => { state with table := state.table.modify last ({ · with next := location }) }
  if !isKnown then countString text
  modify fun state => { state with table := state.table.set! location { isUsed := true, text, ilk } }
  return (location, true)

def setMeaning (location : Nat) (meaning : Meaning) : BibM Unit :=
  modify fun state => { state with table := state.table.modify location ({ · with meaning }) }

def textAt (location : Nat) : BibM ByteArray :=
  return (← get).table[location]!.text

/-- What the function at a location does. -/
@[inline] def functionAt (location : Nat) : BibM Function := do
  match (← get).table[location]!.meaning with
  | .function function => return function
  | _ => confusion "Unknown function class"

/-! ## Strings that are always there -/

/-- §334. The functions of `BuiltIn`, in the same order. -/
def builtInFunctions : List (String × BuiltIn) := [
  ("=", .equals), (">", .greaterThan), ("<", .lessThan), ("+", .plus), ("-", .minus), ("*", .concatenate),
  (":=", .gets), ("add.period$", .addPeriod), ("call.type$", .callType), ("change.case$", .changeCase),
  ("chr.to.int$", .chrToInt), ("cite$", .cite), ("duplicate$", .duplicate), ("empty$", .empty),
  ("format.name$", .formatName), ("if$", .if), ("int.to.chr$", .intToChr), ("int.to.str$", .intToStr),
  ("missing$", .missing), ("newline$", .newline), ("num.names$", .numNames), ("pop$", .pop), ("preamble$", .preamble),
  ("purify$", .purify), ("quote$", .quote), ("skip$", .skip), ("stack$", .stack), ("substring$", .substring),
  ("swap$", .swap), ("text.length$", .textLength), ("text.prefix$", .textPrefix), ("top$", .top), ("type$", .type),
  ("warning$", .warning), ("while$", .while), ("width$", .width), ("write$", .write)]

/-- The number of the field `crossref`, which every entry has. -/
def crossrefField : Nat := 0
/-- The number of the string variable `sort.key$`, which every entry has. -/
def sortKey : Nat := 0

/-- Defines a function that no style has to define. -/
private def define (name : String) (function : Function) : BibM Unit := do
  let (location, _) ← insert name .function
  setMeaning location (.function function)

/-- §336. Puts the strings into the table that BibTeX itself uses. The log says how many strings there are, so it takes
those, too, that this program does not look up. -/
def predefineStrings : BibM Unit := do
  -- §75
  for name in [".aux", ".bbl", ".blg", ".bst", ".bib"] do discard <| insert name .extension
  for name in ["texinputs:", "texbib:"] do discard <| insert name .area
  -- §79
  for name in ["\\citation", "\\bibdata", "\\bibstyle", "\\@input"] do discard <| insert name .auxCommand
  for name in ["entry", "execute", "function", "integers", "iterate", "macro", "read", "reverse", "sort", "strings"] do
    discard <| insert name .styleCommand
  for name in ["comment", "preamble", "string"] do discard <| insert name .databaseCommand
  for (name, function) in builtInFunctions do define name (.builtIn function)
  -- §339
  for name in ["", "default.type"] do
    let (location, _) ← insert name .text
    setMeaning location (.function .stringLiteral)
  for name in ["i", "j", "oe", "OE", "ae", "AE", "aa", "AA", "o", "O", "l", "L", "ss"] do
    discard <| insert name .controlSequence
  -- §340
  define "crossref" (.field crossrefField)
  define "sort.key$" (.entryString sortKey)
  define "entry.max$" (.globalInteger 0)
  define "global.max$" (.globalInteger 1)
  modify fun state => { state with
    fieldCount := 1
    entryStringCount := 1
    globalIntegers := #[.ofNat entryStringSize, .ofNat globalStringSize]
    executionCounts := .replicate builtInFunctions.length 0 }

end Bib
