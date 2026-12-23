import Bib.Database
import Bib.Execute

/-!
# Reading the style file (§146–§217)

A style file is a list of commands. They declare fields and variables, define functions, read the databases, and execute
functions. Each is carried out as soon as it has been read.
-/

namespace Bib

/-! ## Messages and white space -/

/-- Reads the next line of the style file, and returns whether there is one. -/
private def nextLine : BibM Bool := do
  let some style := (← get).style? | return false
  let some style ← readLine style | return false
  modify fun state => { state with style? := some style }
  return true

/-- §149. Skips what is left of a command with an error. A blank line is taken for its end. -/
private def skipCommand {α : Type} : BibM α := do
  print ["-"]
  printStylePlace
  printBadLine
  while (← get).line.last != 0 do
    unless ← nextLine do throw .styleEnd
  moveTo 0
  throw .skip

private def styleError {α : Type} (message : List ByteArray) : BibM α := do
  print message
  skipCommand

/-- §152. Passes over white space, comments and ends of lines. Returns whether anything follows. -/
private def skipWhite : BibM Bool := do
  repeat
    if ← scanWhite then
      if (← nextChar) != '%' then return true
    unless ← nextLine do return false
    moveTo 0
  return false

/-- §153. The same within a command, which has to go on. -/
private def eatWhite (command : String) : BibM Unit := do
  unless ← skipWhite do styleError ["Illegal end of style file in command: ", command]

/-- §167, §168 -/
private def brace (brace : Char) (command : String) : BibM Unit := do
  if (← nextChar) != brace then styleError [s!"\"{brace}\" is missing in command: ", command]
  advance

/-- §166. Reads an identifier, and returns it in lower case. -/
private def identifier (command : String) : BibM ByteArray := do
  let wrong (problem : String) : BibM Unit := do styleError ["\"", .mk #[← nextChar], problem, ", command: ", command]
  match ← scanIdentifier fun c => c == '}' || c == '%' with
  | .valid => pure ()
  | .empty => wrong "\" begins identifier"
  | .badEnd => wrong "\" immediately follows identifier"
  lowerToken

/-- Reads an identifier in braces. -/
private def argument (command : String) : BibM ByteArray := do
  brace '{' command
  eatWhite command
  let name ← identifier command
  return name

/-- Reads the brace that ends an argument. -/
private def argumentEnd (command : String) : BibM Unit := do
  eatWhite command
  brace '}' command

/-! ## Declarations (§169–§176, §201, §202, §215, §216) -/

/-- §169. Defines a function with a new name. Returns its location. -/
private def define (name : ByteArray) (function : BibM Function) : BibM Nat := do
  let (location, isNew) ← insert name .function
  unless isNew do
    print [name, " is already a type \"", (← functionAt location).description, "\" function name\n"]
    skipCommand
  setMeaning location (.function (← function))
  return location

/-- Reads a list of names in braces, and defines a function for each. -/
private def declareAll (command : String) (function : BibM Function) : BibM Unit := do
  eatWhite command
  brace '{' command
  eatWhite command
  while (← nextChar) != '}' do
    discard <| define (← identifier command) function
    eatWhite command
  advance

/-- Returns how many there are of something, and counts one more. -/
private def number (count : State → Nat) (setCount : State → Nat → State) : BibM Nat :=
  modifyGet fun state => (count state, setCount state (count state + 1))

/-- §170–§176 -/
private def entryCommand : BibM Unit := do
  if (← get).hasEntryCommand then styleError ["Illegal, another entry command"]
  modify ({ · with hasEntryCommand := true })
  declareAll "entry" do return .field (← number (·.fieldCount) ({ · with fieldCount := · }))
  eatWhite "entry"
  if (← get).fieldCount == crossrefField + 1 then
    print ["Warning--I didn't find any fields"]
    printStylePlace
    markWarning
  declareAll "entry" do
    return .entryInteger (← number (·.entryIntegerCount) ({ · with entryIntegerCount := · }))
  declareAll "entry" do
    return .entryString (← number (·.entryStringCount) ({ · with entryStringCount := · }))

/-- §201, §202 -/
private def integersCommand : BibM Unit :=
  declareAll "integers" do
    let number := (← get).globalIntegers.size
    modify fun state => { state with globalIntegers := state.globalIntegers.push 0 }
    return .globalInteger number

/-- §215, §216 -/
private def stringsCommand : BibM Unit :=
  declareAll "strings" do
    let number := (← get).globalStrings.size
    let size := (← get).room.globalStrings
    if number == size then
      logGrowth "glb_str_ptr" 4 (size + 10) size
      logGrowth "global_strs" (globalStringSize + 1) (size + 10) size
      logGrowth "glb_str_end" 4 (size + 10) size
      modify ({ · with room.globalStrings := size + 10 })
    modify fun state => { state with globalStrings := state.globalStrings.push (.empty, true) }
    return .globalString number

/-! ## Definitions of functions (§180–§200) -/

/-- §183. Reports an error in a token of a definition, and skips the token. -/
private def tokenError (message : List ByteArray) : BibM Unit := do
  print message
  print ["-"]
  printStylePlace
  markError
  discard <| scanTo fun c => isWhite c || c == '}' || c == '%'

/-- §186. Checks that something separates a literal from what follows it. -/
private def isLiteralEnd : BibM Bool := do
  let c ← nextChar
  if isWhite c || c == '}' || c == '%' || (← isAtLineEnd) then return true
  tokenError ["\"", .mk #[c], "\" can't follow a literal"]
  return false

/-- §192, §193, §199. Reads the name of a function that has been defined before the one at `defined`. -/
private def functionName (defined : Nat) : BibM (Option Nat) := do
  discard <| scanTo fun c => isWhite c || c == '}' || c == '%'
  let name ← lowerToken
  let some location ← find? name .function
    | tokenError [name, " is an unknown function"]
      return none
  if location != defined then return some location
  -- §184
  print ["Curse you, wizard, before you recurse me:\nfunction ", name, " is illegal in its own definition\n"]
  tokenError []
  return none

/-- §189–§193, §199. Reads the next function of a definition, unless it is one in braces. -/
private def nextStep (defined : Nat) : BibM (Option Step) := do
  let c ← nextChar
  if c == '#' then
    advance
    let some value ← scanInteger
      | tokenError ["Illegal integer in integer literal"]
        return none
    let (location, _) ← insert (← token) .integer
    setMeaning location (.function (.integerLiteral value))
    return if ← isLiteralEnd then some (.execute location) else none
  else if c == '"' then
    advance
    unless ← scanTo (· == '"') do
      tokenError ["No `\"' to end string literal"]
      return none
    let (location, _) ← insert (← token) .text
    setMeaning location (.function .stringLiteral)
    advance
    return if ← isLiteralEnd then some (.execute location) else none
  else if c == '\'' then
    advance
    return (← functionName defined).map .quote
  else return (← functionName defined).map .execute

/-- §187, §194, §200. Reads the definition of a function in braces, after the first one. Functions in braces can be nested. -/
private partial def definition (location defined : Nat) : BibM Unit := do
  let mut steps := #[]
  -- The numbers are those of BibTeX, where a function that is not executed takes two places.
  let mut size := 0
  let mut room := 50
  let mut isDone := false
  while !isDone do
    eatWhite "function"
    let c ← nextChar
    let step? ←
      if c == '}' then pure (some .finish)
      else if c == '{' then
        let (location, isNew) ← insert s!"'{(← get).implicitFunctions}" .function
        unless isNew do confusion "Already encountered implicit function"
        modify fun state => { state with implicitFunctions := state.implicitFunctions + 1 }
        setMeaning location (.function (.wizardDefined 0))
        pure (some (.quote location))
      else nextStep defined
    if let some step := step? then
      steps := steps.push step
      size := size + (if step matches .quote _ then 2 else 1)
      if size > room then
        logGrowth "singl_function" 4 (room + 50) room
        room := room + 50
      if c == '{' then
        advance
        let .quote inner := step | unreachable!
        try definition inner defined catch
          -- The definition around it goes on after an error.
          | .skip => pure ()
          | stop => throw stop
    isDone := c == '}'
  while size + (← get).definitionSize > (← get).room.definitions do
    let oldSize := (← get).room.definitions
    logGrowth "wiz_functions" 4 (oldSize + 3000) oldSize
    modify ({ · with room.definitions := oldSize + 3000 })
  setMeaning location (.function (.wizardDefined (← get).definitions.size))
  modify fun state => { state with
    definitions := state.definitions ++ steps, definitionSize := state.definitionSize + size }
  advance

/-- §180–§182 -/
private def functionCommand : BibM Unit := do
  eatWhite "function"
  let name ← argument "function"
  -- If there is an error in its definition, the function does what the first one of the style does.
  let location ← define name (return .wizardDefined 0)
  if name == "default.type" then modify ({ · with defaultType? := some location })
  argumentEnd "function"
  eatWhite "function"
  brace '{' "function"
  definition location location

/-! ## The other commands -/

/-- §205–§209 -/
private def macroCommand : BibM Unit := do
  if (← get).hasReadCommand then styleError ["Illegal, macro command after read command"]
  eatWhite "macro"
  let name ← argument "macro"
  let (location, isNew) ← insert name .macro
  unless isNew do styleError [name, " is already defined as a macro"]
  setMeaning location (.macro name)
  argumentEnd "macro"
  eatWhite "macro"
  brace '{' "macro"
  eatWhite "macro"
  unless (← nextChar) == '"' do styleError ["A macro definition must be \"-delimited"]
  advance
  unless ← scanTo (· == '"') do styleError ["There's no `\"' to end macro definition"]
  let text ← token
  let (textLocation, _) ← insert text .text
  setMeaning textLocation (.function .stringLiteral)
  setMeaning location (.macro text)
  advance
  argumentEnd "macro"

/-- §211 -/
private def readCommand : BibM Unit := do
  if (← get).hasReadCommand then styleError ["Illegal, another read command"]
  modify ({ · with hasReadCommand := true })
  unless (← get).hasEntryCommand do styleError ["Illegal, read command before entry command"]
  let { buffer, last, next, .. } := (← get).line
  let rest := buffer.extract next last
  readDatabases
  modify fun state => { state with
    line.buffer := rest.copySlice 0 state.line.buffer next rest.size, line.last := last, line.next := next }

/-- §177, §178, §203, §212. Reads the name of a function that is to be executed. -/
private def functionToExecute (command : String) : BibM Nat := do
  unless (← get).hasReadCommand do styleError [s!"Illegal, {command} command before read command"]
  eatWhite command
  let name ← argument command
  let some location ← find? name .function | styleError [name, " is an unknown function"]
  let function ← functionAt location
  unless function matches .builtIn _ | .wizardDefined _ do
    styleError [name, " has bad function type ", function.description]
  argumentEnd command
  return location

/-- §154, §155. Reads and carries out a command. -/
private def styleCommand : BibM Unit := do
  discard <| scanTo (!isAlpha ·)
  let word ← token
  if word.isEmpty then styleError ["\"", .mk #[← nextChar], "\" can't start a style-file command"]
  let name ← lowerToken
  match String.fromUTF8? name with
  | some "entry" => entryCommand
  | some "execute" => executeOnce (← functionToExecute "execute")
  | some "function" => functionCommand
  | some "integers" => integersCommand
  | some "iterate" => executeForAll (← functionToExecute "iterate") (isReversed := false)
  | some "macro" => macroCommand
  | some "read" => readCommand
  | some "reverse" => executeForAll (← functionToExecute "reverse") (isReversed := true)
  | some "sort" =>
    unless (← get).hasReadCommand do styleError ["Illegal, sort command before read command"]
    sortEntries
  | some "strings" => stringsCommand
  | _ => styleError [name, " is an illegal style-file command"]

/-- §151. Reads the style file, and does what it says. -/
def runStyle : BibM Unit := do
  moveTo (← get).line.last
  while ← skipWhite do
    try styleCommand catch
      | .skip => pure ()
      | .styleEnd => return
      | stop => throw stop

end Bib
