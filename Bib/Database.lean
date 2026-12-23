import Bib.AuxFile
import Bib.CrossReferences

/-!
# Reading the databases (§218–§289)

A database has entries, and commands that define macros or give text to put before the reference list. The value of a
field or a macro is a list of tokens with `#` between them.
-/

namespace Bib

/-! ## Messages and white space -/

private def currentDatabase : BibM Source :=
  return (← get).databases[(← get).database]!

/-- §220 -/
private def printPlace : BibM Unit := do
  let { name, lineNumber, .. } ← currentDatabase
  print ["--line ", s!"{lineNumber} of file ", name, "\n"]

/-- §221. Reports an error, and skips the rest of the entry or of the command. -/
private def bibError {α : Type} (isCommand : Bool) (message : List ByteArray) : BibM α := do
  print message
  print ["-"]
  printPlace
  printBadLine
  print ["I'm skipping whatever remains of this ", if isCommand then "command\n" else "entry\n"]
  throw .skip

/-- §222 -/
private def bibWarning (message : List ByteArray) : BibM Unit := do
  print message
  print ["\n"]
  printPlace
  markWarning

/-- Reads the next line of the database, and returns whether there is one. -/
private def nextLine : BibM Bool := do
  let some database ← readLine (← currentDatabase) | return false
  modify fun state => { state with databases := state.databases.set! state.database database }
  moveTo 0
  return true

/-- §228, §229. Passes over white space and ends of lines. -/
private partial def eatWhite (isCommand : Bool) : BibM Unit := do
  if ← scanWhite then return
  unless ← nextLine do bibError isCommand ["Illegal end of database file"]
  eatWhite isCommand

/-- §230 -/
private def expected {α : Type} (isCommand : Bool) (first second : Char) : BibM α :=
  bibError isCommand [s!"I was expecting a `{first}' or a `{second}'"]

/-- §235. Scans an identifier. Besides white space, only the given characters may follow it. -/
private def identifier (isCommand : Bool) (what : String) (canFollow : UInt8 → Bool) : BibM Unit := do
  match ← scanIdentifier canFollow with
  | .valid => return
  | .empty => bibError isCommand ["You're missing ", what]
  | .badEnd => bibError isCommand ["\"", .mk #[← nextChar], "\" immediately follows ", what]

/-- Passes over the brace or parenthesis that opens a command or an entry. Returns the one that closes it. -/
private def openingDelimiter (isCommand : Bool) : BibM Char := do
  let c ← nextChar
  unless c == '{' || c == '(' do expected isCommand '{' '('
  advance
  eatWhite isCommand
  return if c == '{' then '}' else ')'

/-- §231 -/
private def equalsSign (isCommand : Bool) : BibM Unit := do
  unless (← nextChar) == '=' do bibError isCommand ["I was expecting an \"=\""]
  advance

/-! ## Values (§247–§265) -/

/-- What a value is for. -/
private inductive Target where
  | preamble
  /-- The macro at this location of the hash table. -/
  | macro (location : Nat)
  | field (entry field : Nat) (name : ByteArray)
  /-- The value is not used. -/
  | nothing

private def Target.isCommand : Target → Bool
  | .preamble | .macro _ => true
  | _ => false

private def Target.isUsed : Target → Bool
  | .nothing => false
  | _ => true

/-- §251. Adds characters to a value. -/
private partial def addPiece (value piece : ByteArray) : BibM ByteArray := do
  let size := (← get).room.buffer
  if value.size + piece.size > size then
    log [s!"Field filled up at {piece.get! (size - value.size)}, reallocating.\n"]
    growBuffers
    addPiece value piece
  else return value ++ piece

/-- §252. Adds a space to a value if there is white space, and passes over that. -/
private def compressWhite (isCommand : Bool) (value : ByteArray) : BibM ByteArray := do
  unless isWhite (← nextChar) || (← isAtLineEnd) do return value
  let value ← addPiece value " "
  eatWhite isCommand
  return value

/-- §254–§257. Scans up to the delimiter that ends a string, which is not one inside braces. -/
private partial def scanString (target : Target) (delimiter : Char) (level : Nat) (value : ByteArray) :
    BibM ByteArray := do
  let c ← nextChar
  if level == 0 && c == delimiter then return value
  if level == 0 && c == '}' then bibError target.isCommand ["Unbalanced braces"]
  let level := if c == '{' then level + 1 else if c == '}' then level - 1 else level
  let start := (← get).line.next
  advance
  unless c == '{' || c == '}' do
    discard <| scanTo fun c => isWhite c || c == '{' || c == '}' || c == delimiter
  if target.isUsed then
    let { buffer, next, .. } := (← get).line
    let value ← compressWhite target.isCommand (← addPiece value (buffer.extract start next))
    scanString target delimiter level value
  else
    eatWhite target.isCommand
    scanString target delimiter level value

/-- §253. Scans a string, with what delimits it. -/
private def stringValue (target : Target) (delimiter : Char) (value : ByteArray) : BibM ByteArray := do
  advance
  let value ← compressWhite target.isCommand value
  let isDouble := value.size > 1 && value.get! (value.size - 1) == ' ' && value.get! (value.size - 2) == ' '
  let value ← scanString target delimiter 0 (if isDouble then value.extract 0 (value.size - 1) else value)
  advance
  return value

/-- §234 -/
private def macroWarning (name : ByteArray) (problem : String) : BibM Unit :=
  bibWarning ["Warning--string name \"", name, "\" is ", problem]

/-- §259, §260. Scans the name of a macro, and adds what it stands for. -/
private def macroValue (target : Target) (closing : Char) (value : ByteArray) : BibM ByteArray := do
  identifier target.isCommand "a field part" fun c => c == ',' || c == closing || c == '#'
  unless target.isUsed do return value
  let name ← lowerToken
  let { location, isFound, .. } ← search name .macro
  let mut isUsable := isFound
  if let .macro defined := target then
    -- This compares locations as BibTeX does, though the search for an undefined name can end at the same one.
    if location == defined then
      isUsable := false
      macroWarning name "used in its own definition"
  unless isFound do macroWarning name "undefined"
  let .macro definition := (← get).table[location]!.meaning | return value
  unless isUsable do return value
  let last? := if value.isEmpty then none else some (value.get! (value.size - 1))
  let (piece, _) := definition.foldl (init := (ByteArray.empty, last?)) fun (piece, last?) c =>
    if !isWhite c then (piece.push c, some c)
    else if last? == some (' ' : UInt8) then (piece, last?)
    else (piece.push ' ', some ' ')
  addPiece value piece

/-- §250. Scans a token and the white space after it. -/
private def valueToken (target : Target) (closing : Char) (value : ByteArray) : BibM ByteArray := do
  let c ← nextChar
  let value ←
    if c == '{' then stringValue target '}' value
    else if c == '"' then stringValue target '"' value
    else if isNumeric c then
      discard <| scanTo (!isNumeric ·)
      if target.isUsed then addPiece value (← token) else pure value
    else macroValue target closing value
  eatWhite target.isCommand
  return value

/-- §226. Makes room for this many fields. -/
private def reserveFields (count : Nat) : BibM Unit := do
  let oldSize := (← get).room.fields
  if count > oldSize then
    logGrowth "field_info" 4 (count + 5000) oldSize
    modify fun state => { state with room.fields := count + 5000 }

/-- §265. Puts the cite key at a location of the hash table after the entries that there are so far. -/
private def addEntry (location lower : Nat) : BibM Unit := do
  let { entryCount := number, fieldCount, .. } ← get
  reserveEntry number
  reserveFields (fieldCount * (number + 1))
  let entry := { key := ← textAt location, fields := .replicate fieldCount none }
  setMeaning location (.cite number)
  setMeaning lower (.lowerCite location)
  modify fun state => { state with
    entryCount := number + 1
    entries := if number < state.entries.size then state.entries.set! number entry else state.entries.push entry }

/-- The location of the cite key that a key in lower case belongs to, and the number of its entry. -/
private def citeAt (lower : Nat) : BibM (Nat × Nat) := do
  let .lowerCite location := (← get).table[lower]!.meaning | confusion "Cite hash error"
  let .cite number := (← get).table[location]!.meaning | confusion "Cite hash error"
  return (location, number)

/-- §264. Counts a reference to an entry, which is added if nothing has referred to it before. -/
private def countReference (key : ByteArray) : BibM Unit := do
  let (lower, isNew) ← insert (lowerCase key) .lowerCite
  if isNew then
    let (location, isNew) ← insert key .cite
    unless isNew do confusion "Cite hash error"
    addEntry location lower
  let (_, number) ← citeAt lower
  modifyEntry number fun entry => { entry with references := entry.references + 1 }

/-- §261–§263. Gives a value to what it is for. -/
private def storeValue (target : Target) (value : ByteArray) : BibM Unit := do
  let value := if target.isCommand then value else
    let stop := if value.size > 0 && value.get! (value.size - 1) == ' ' then value.size - 1 else value.size
    value.extract (if stop > 0 && value.get! 0 == ' ' then 1 else 0) stop
  let (location, _) ← insert value .text
  setMeaning location (.function .stringLiteral)
  match target with
  | .preamble => modify fun state => { state with preambles := state.preambles.push value }
  | .macro location => setMeaning location (.macro value)
  | .field number field name =>
    let entry := (← get).entries[number]!
    if entry.fields[field]!.isSome then
      bibWarning ["Warning--I'm ignoring ", entry.key, "'s extra \"", name, "\" field"]
    else
      modifyEntry number fun entry => { entry with fields := entry.fields.set! field (some value) }
      if field == crossrefField && !(← get).allEntries then countReference value
  | .nothing => return

/-- §249. Reads a value and the white space after it. -/
private partial def readValue (target : Target) (closing : Char) : BibM Unit := do
  let rec moreTokens (value : ByteArray) : BibM ByteArray := do
    unless (← nextChar) == '#' do return value
    advance
    eatWhite target.isCommand
    moreTokens (← valueToken target closing value)
  let value ← moreTokens (← valueToken target closing .empty)
  if target.isUsed then storeValue target value

/-! ## Commands (§239–§246) -/

private def closingDelimiter (closing : Char) (command : String) : BibM Unit := do
  unless (← nextChar) == closing do bibError true [s!"Missing \"{closing}\" in {command} command"]
  advance

/-- §242 -/
private def preambleCommand : BibM Unit := do
  if (← get).preambles.size == (← get).room.databases then growDatabases
  eatWhite true
  let closing ← openingDelimiter true
  readValue .preamble closing
  closingDelimiter closing "preamble"

/-- §243–§246 -/
private def stringCommand : BibM Unit := do
  eatWhite true
  let closing ← openingDelimiter true
  identifier true "a string name" (· == '=')
  let name ← lowerToken
  let (location, _) ← insert name .macro
  setMeaning location (.macro name)
  eatWhite true
  equalsSign true
  eatWhite true
  readValue (.macro location) closing
  closingDelimiter closing "string"

/-! ## Entries (§266–§275) -/

/-- §268, §270. Whether an entry with this key has been read before, if `number` is the number of the key. -/
private def isRepeated (lower : ByteArray) (number : Nat) : BibM Bool := do
  let { allEntries, citedBefore, citedKeys, foundKeys, entries, .. } ← get
  if allEntries && citedBefore ≤ number && number < citedKeys.size then
    -- The number of a key that was cited can now be that of another entry.
    return foundKeys[number]! || lowerCase citedKeys[number]! != lower
  return !entries[number]! matches { type := .unknown, .. }

/-- §267–§272. Finds the entry with the key that has been scanned, or adds it if all entries are used. Returns its number,
or `none` if it is not used. -/
private def entryFor (key : ByteArray) : BibM (Option Nat) := do
  let { allEntries, citedBefore, citedKeys, .. } ← get
  let lowerKey := lowerCase key
  match ← find? lowerKey .lowerCite with
  | some lower =>
    let (location, number) ← citeAt lower
    if ← isRepeated lowerKey number then bibError false ["Repeated entry"]
    if !allEntries && number ≥ citedKeys.size then
      -- §269. Other entries refer to this one. It goes by its own key and not by theirs.
      let (location, isNew) ← insert key .cite
      if isNew then
        setMeaning lower (.lowerCite location)
        setMeaning location (.cite number)
        modifyEntry number ({ · with key })
    if !allEntries || number < citedBefore then return some number
    modify fun state => { state with foundKeys := state.foundKeys.set! number true }
    addEntry location lower
  | none =>
    unless allEntries do return none
    let (lower, _) ← insert lowerKey .lowerCite
    let (location, isNew) ← insert key .cite
    unless isNew do confusion "Cite hash error"
    addEntry location lower
  return some ((← get).entryCount - 1)

/-- §275. Reads the name of a field, up to its value. -/
private def fieldName (entry? : Option Nat) : BibM Target := do
  identifier false "a field name" (· == '=')
  let mut target := Target.nothing
  if let some entry := entry? then
    let name ← lowerToken
    if let some location ← find? name .function then
      if let .field field ← functionAt location then target := .field entry field name
  eatWhite false
  equalsSign false
  return target

/-- §274 -/
private partial def readFields (entry? : Option Nat) (closing : Char) : BibM Unit := do
  let c ← nextChar
  unless c == closing do
    unless c == ',' do expected false ',' closing
    advance
    eatWhite false
    unless (← nextChar) == closing do
      let target ← fieldName entry?
      eatWhite false
      readValue target closing
      return ← readFields entry? closing
  advance

/-- §238. The type that an entry has by its name, which must be that of a function of the style. -/
private def typeNamed (name : ByteArray) : BibM EntryType := do
  let some location ← find? name .function | return .undefined
  return if (← functionAt location) matches .wizardDefined _ then .defined location else .undefined

/-- §236–§238. Reads the next entry or command. -/
private def readItem : BibM Unit := do
  while !(← scanTo (· == '@')) do
    unless ← nextLine do return
  advance
  eatWhite false
  identifier false "an entry type" fun c => c == '{' || c == '('
  let type ← lowerToken
  if type == "comment" then return
  if type == "preamble" then return ← preambleCommand
  if type == "string" then return ← stringCommand
  let type ← typeNamed type
  eatWhite false
  let closing ← openingDelimiter false
  discard <| scanTo fun c => isWhite c || c == ',' || c == closing && closing == '}'
  let key ← token
  let entry? ← entryFor key
  if let some entry := entry? then
    -- §273
    modifyEntry entry ({ · with type })
    if type matches .undefined then
      bibWarning ["Warning--entry type for \"", key, "\" isn't style-file defined"]
  eatWhite false
  readFields entry? closing

/-! ## All databases (§223–§227) -/

/-- §225, §227. Gets the cited entries ready for the databases. -/
private def startReading : BibM Unit := do
  let { entries, fieldCount, allEntries, citedBefore, .. } ← get
  reserveFields (fieldCount * entries.size)
  modify fun state => { state with
    isReading := true
    citedKeys := entries.map (·.key)
    foundKeys := .replicate entries.size false
    entryCount := if allEntries then citedBefore else entries.size
    entries := entries.map ({ · with fields := .replicate fieldCount none }) }

/-- §223. Reads the databases, and settles which entries there are. -/
def readDatabases : BibM Unit := do
  startReading
  for number in [0:(← get).databases.size] do
    modify ({ · with database := number })
    print [s!"Database file #{number + 1}: ", (← currentDatabase).name, "\n"]
    moveTo (← get).line.last
    repeat
      let { next, bytes, .. } ← currentDatabase
      -- What follows an entry in the last line of a file is not read.
      if next ≥ bytes.size then break
      try readItem catch
        | .skip => pure ()
        | stop => throw stop
  modify ({ · with isReading := false })
  settleEntries

end Bib
