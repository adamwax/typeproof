import Bib.Names
import Bib.Output

/-!
# Executing the functions of a style (§296–§306, §316, §317, §325–§454)

A function that finds something wrong reports it, and leaves the result on the stack that it would have for an empty
string or 0.
-/

namespace Bib

/-! ## Taking arguments from the stack -/

/-- A type of literal that functions take. -/
private inductive Needed : Type → Type 1 where
  | integer : Needed Int32
  | string : Needed (ByteArray × Bool)
  | function : Needed Nat

private def Needed.name {α : Type} : Needed α → String
  | .integer => "an integer"
  | .string => "a string"
  | .function => "a function"

@[inline] private def Needed.from? {α : Type} : Needed α → Literal → Option α
  | .integer, .integer value => some value
  | .string, .string text isNew => some (text, isNew)
  | .function, .function location => some location
  | _, _ => none

/-- Uses a literal if it is of the right type, or else reports it and does something else. -/
@[inline] private def expect {α : Type} (literal : Literal) (needed : Needed α) (otherwise : BibM Unit) (use : α → BibM Unit) :
    BibM Unit := do
  match needed.from? literal with
  | some value => use value
  | none =>
    wrongLiteral literal needed.name
    otherwise

/-! ## Comparing and calculating (§345–§349) -/

/-- §345 -/
private def equals : BibM Unit := do
  let first ← pop
  let second ← pop
  match first, second with
  | .integer a, .integer b => pushBool (a == b)
  | .string a _, .string b _ => pushBool (a == b)
  | .nothing, _ | _, .nothing => pushInteger 0
  | .function _, .function _ | .missing _, .missing _ =>
    executionError ((← describe first) ++ [", not an integer or a string,".toUTF8])
    pushInteger 0
  | _, _ =>
    print ((← describe first) ++ [", ".toUTF8] ++ (← describe second) ++ ["\n".toUTF8])
    executionError ["---they aren't the same literal types"]
    pushInteger 0

/-- §346–§349. Takes two integers, and leaves what a function makes of the lower one and the upper one. -/
private def calculate (function : Int32 → Int32 → Int32) : BibM Unit := do
  let upper ← pop
  let lower ← pop
  expect upper .integer (pushInteger 0) fun upper =>
    expect lower .integer (pushInteger 0) fun lower => pushInteger (function lower upper)

private def compareWith (test : Int32 → Int32 → Bool) : BibM Unit :=
  calculate fun a b => if test a b then 1 else 0

/-! ## Strings -/

/-- §350–§353. Puts two strings together. If one of them is empty, the other can remain what it is. -/
private def concatenate : BibM Unit := do
  let upper ← pop
  let lower ← pop
  expect upper .string (pushKnown "") fun (after, isAfterNew) =>
    expect lower .string (pushKnown "") fun (before, isBeforeNew) => do
      if before.isEmpty && !(isBeforeNew && isAfterNew) then push upper
      else if after.isEmpty && !isBeforeNew then push lower
      else pushNew (before ++ after)

/-- §360–§362. Adds a period to a string, unless one of `.?!` is at its end, apart from braces. -/
private def addPeriod : BibM Unit := do
  let literal ← pop
  expect literal .string (pushKnown "") fun (text, _) => do
    if text.isEmpty then return ← pushKnown ""
    let last := text.foldl (init := text.get! 0) fun last c => if c == '}' then last else c
    if last == '.' || last == '?' || last == '!' then push literal else pushNew (text.push '.')

/-- §364, §366 -/
private def changeCaseOf : BibM Unit := do
  let how ← pop
  let what ← pop
  expect how .string (pushKnown "") fun (how, _) =>
    expect what .string (pushKnown "") fun (text, _) => do
      let conversion ←
        if lowerCase how == "t" then pure Conversion.title
        else if lowerCase how == "l" then pure .lower
        else if lowerCase how == "u" then pure .upper
        else do
          executionError [how, " is an illegal case-conversion string"]
          pure .none
      reserveBuffer text.size
      let { value := (result, isAfterColon), mismatches } := changeCase conversion text (← get).isAfterColon
      modify ({ · with isAfterColon })
      reportMismatches text mismatches
      pushNew result

/-- §377 -/
private def characterToInteger : BibM Unit := do
  expect (← pop) .string (pushInteger 0) fun (text, _) => do
    if text.size == 1 then pushInteger (.ofNat (text.get! 0).toNat)
    else
      executionError ["\"", text, "\" isn't a single character"]
      pushInteger 0

/-- §422 -/
private def integerToCharacter : BibM Unit := do
  expect (← pop) .integer (pushKnown "") fun value => do
    if 0 ≤ value && value ≤ 127 then pushNew (.mk #[value.toInt.toNat.toUInt8])
    else
      executionError [s!"{value} isn't valid ASCII"]
      pushKnown ""

/-- §380, §381 -/
private def isBlank (text : ByteArray) : Bool := text.data.all isWhite

/-- §379 -/
private def duplicate : BibM Unit := do
  let literal ← pop
  push literal
  push literal

/-- §439, §440 -/
private def swap : BibM Unit := do
  let upper ← pop
  let lower ← pop
  if let .string _ true := upper then
    -- BibTeX keeps the lower string in a buffer meanwhile.
    if let .string text true := lower then reserveBuffer text.size
  push upper
  push lower

/-- §437, §438. Takes some characters of a string. A negative start counts from its end. -/
private def substring : BibM Unit := do
  let count ← pop
  let start ← pop
  let literal ← pop
  let otherwise := pushKnown ""
  expect count .integer otherwise fun count =>
    expect start .integer otherwise fun start =>
      expect literal .string otherwise fun (text, _) => do
        let size : Int := text.size
        let count := count.toInt
        let start := start.toInt
        if count ≥ size && (start == 1 || start == -1) then push literal
        else if count ≤ 0 || start == 0 || start > size || start < -size then otherwise
        else
          let count := min count (size - (start.natAbs - 1))
          let first := if start > 0 then start - 1 else size - (start.natAbs - 1) - count
          pushNew (text.extract first.toNat (first + count).toNat)

/-- §443 -/
private def takePrefix : BibM Unit := do
  let count ← pop
  let text ← pop
  expect count .integer (pushKnown "") fun count =>
    expect text .string (pushKnown "") fun (text, _) => do
      if count ≤ 0 then pushKnown "" else pushNew (textPrefix text count.toInt.toNat)

/-- §429 -/
private def joinPreambles : BibM Unit := do
  let mut text := .empty
  for preamble in (← get).preambles do
    reserveBuffer (text.size + preamble.size)
    text := text ++ preamble
  pushNew text

/-! ## Entries (§363, §378, §424, §447) -/

/-- Uses the entry that functions are executed for, or reports that there is none. -/
@[inline] private def withEntry (use : Nat → Entry → BibM Unit) : BibM Unit := do
  let { entry?, entries, .. } ← get
  match entry? with
  | some number => use number (entries[number]?.getD default)
  | none => noEntryError

/-- §424 -/
private def isMissing : BibM Unit := do
  let literal ← pop
  withEntry fun _ _ => do
    match literal with
    | .missing _ => pushInteger 1
    | .string .. | .nothing => pushInteger 0
    | _ =>
      executionError ((← describe literal) ++ [", not a string or missing field,".toUTF8])
      pushInteger 0

/-- §380 -/
private def isEmpty : BibM Unit := do
  let literal ← pop
  match literal with
  | .missing _ => pushInteger 1
  | .string text _ => pushBool (isBlank text)
  | .nothing => pushInteger 0
  | _ =>
    executionError ((← describe literal) ++ [", not a string or missing field,".toUTF8])
    pushInteger 0

/-! ## Variables (§354–§359) -/

/-- §158 -/
def Function.description : Function → String
  | .builtIn _ => "built-in"
  | .wizardDefined _ => "wizard-defined"
  | .integerLiteral _ => "integer-literal"
  | .stringLiteral => "string-literal"
  | .field _ => "field"
  | .entryInteger _ => "integer-entry-variable"
  | .entryString _ => "string-entry-variable"
  | .globalInteger _ => "integer-global-variable"
  | .globalString _ => "string-global-variable"

/-- §356. Cuts a string off if it is too long for a variable. -/
private def cutTo (size : Nat) (kind : String) (text : ByteArray) : BibM ByteArray := do
  if text.size ≤ size then return text
  executionWarning [s!"Warning--you've exceeded {size}, the {kind}-string-size,"]
  print ["*Please notify the bibstyle designer*\n"]
  return text.extract 0 size

/-- §354–§359. Gives a value to a variable. -/
private def assign : BibM Unit := do
  let target ← pop
  let value ← pop
  expect target .function (pure ()) fun location => do
    match ← functionAt location with
    | .entryInteger number => do
      let some entry := (← get).entry? | noEntryError
      expect value .integer (pure ()) fun value =>
        modifyEntry entry fun entry => { entry with integers := entry.integers.set! number value }
    | .entryString number => do
      let some entry := (← get).entry? | noEntryError
      expect value .string (pure ()) fun (text, _) => do
        let text ← cutTo entryStringSize "entry" text
        -- BibTeX ends the string with this character.
        let text := text.extract 0 (skipWhile text (· != 127) text.size 0)
        modifyEntry entry fun entry => { entry with strings := entry.strings.set! number text }
    | .globalInteger number =>
      expect value .integer (pure ()) fun value =>
        modify fun state => { state with globalIntegers := state.globalIntegers.set! number value }
    | .globalString number =>
      expect value .string (pure ()) fun (text, isNew) => do
        let text ← if isNew then cutTo globalStringSize "global" text else pure text
        modify fun state => { state with globalStrings := state.globalStrings.set! number (text, isNew) }
    | function =>
      print ["You can't assign to type ", function.description]
      executionError [", a nonvariable function class"]

/-! ## Executing functions -/

@[noinline] private def increment (counts : Array Nat) (index : Nat) : Array Nat :=
  counts.modify index (· + 1)

@[noinline] private def State.countExecution (state : State) (function : BuiltIn) : State :=
  { state with executionCounts := increment state.executionCounts function.ctorIdx }

/-- §325. Does what the function at this location of the hash table does. -/
partial def execute (location : Nat) : BibM Unit := do
  match ← functionAt location with
  | .builtIn function => executeBuiltIn function
  | .wizardDefined start => executeSteps start
  | .integerLiteral value => pushInteger value
  | .stringLiteral => pushKnown (← textAt location)
  -- §327–§330
  | .field number =>
    withEntry fun _ { fields, .. } => do
      match fields[number]?.join with
      | some value => pushKnown value
      | none => push (.missing (← textAt location))
  | .entryInteger number => withEntry fun _ { integers, .. } => pushInteger (integers[number]?.getD 0)
  | .entryString number => withEntry fun _ { strings, .. } => pushNew (strings[number]?.getD .empty)
  | .globalInteger number => pushInteger (← get).globalIntegers[number]!
  | .globalString number =>
    let (text, isNew) := (← get).globalStrings[number]!
    push (.string text isNew)
where
  /-- §326. Goes through the definition of a function. -/
  executeSteps (next : Nat) : BibM Unit := do
    match (← get).definitions[next]?.getD .finish with
    | .execute function =>
      execute function
      executeSteps (next + 1)
    | .quote function =>
      push (.function function)
      executeSteps (next + 1)
    | .finish => return
  /-- §341 -/
  executeBuiltIn (function : BuiltIn) : BibM Unit := do
    modify (·.countExecution function)
    match function with
    | .equals => equals
    | .greaterThan => compareWith (decide <| · > ·)
    | .lessThan => compareWith (decide <| · < ·)
    | .plus => calculate (· + ·)
    | .minus => calculate (· - ·)
    | .concatenate => concatenate
    | .gets => assign
    | .addPeriod => addPeriod
    | .callType =>
      -- §363
      withEntry fun _ { type, .. } => do
        match type, (← get).defaultType? with
        | .defined location, _ | .undefined, some location => execute location
        | .undefined, none => executeBuiltIn .skip
        | .unknown, _ => return
    | .changeCase => changeCaseOf
    | .chrToInt => characterToInteger
    | .cite => withEntry fun _ { key, .. } => pushKnown key
    | .duplicate => duplicate
    | .empty => isEmpty
    | .formatName =>
      -- §382
      let format ← pop
      let number ← pop
      let names ← pop
      expect format .string (pushKnown "") fun (format, _) =>
        expect number .integer (pushKnown "") fun number =>
          expect names .string (pushKnown "") fun (names, _) => do pushNew (← formatName names number format)
    | .if =>
      -- §421
      let otherwise ← pop
      let consequence ← pop
      let condition ← pop
      expect otherwise .function (pure ()) fun otherwise =>
        expect consequence .function (pure ()) fun consequence =>
          expect condition .integer (pure ()) fun condition =>
            execute (if condition > 0 then consequence else otherwise)
    | .intToChr => integerToCharacter
    | .intToStr => do expect (← pop) .integer (pushKnown "") fun value => pushNew (toString value)
    | .missing => isMissing
    | .newline => endLine
    | .numNames => do
      expect (← pop) .string (pushInteger 0) fun (names, _) => do
        reserveBuffer names.size
        pushInteger (.ofNat (← countNames names))
    | .pop => discard pop
    | .preamble => joinPreambles
    | .purify => do
      expect (← pop) .string (pushKnown "") fun (text, _) => do
        reserveBuffer text.size
        pushNew (purify text)
    | .quote => pushNew "\""
    | .skip => return
    | .stack => popAndPrintAll
    | .substring => substring
    | .swap => swap
    | .textLength => do
      expect (← pop) .string (pushKnown "") fun (text, _) =>
        pushInteger (.ofNat (extentOf text (text.size + 1)).characters)
    | .textPrefix => takePrefix
    | .top => popAndPrint
    | .type =>
      -- §447
      withEntry fun _ { type, .. } => do
        pushKnown (← if let .defined location := type then textAt location else pure .empty)
    | .warning => do
      -- §448
      expect (← pop) .string (pure ()) fun (text, _) => do
        print ["Warning--", text, "\n"]
        markWarning
    | .while => do
      -- §449
      let body ← pop
      let condition ← pop
      expect body .function (pure ()) fun body =>
        expect condition .function (pure ()) fun condition => do
          repeat
            execute condition
            let result ← pop
            if let .integer value := result then
              if value ≤ 0 then break
              execute body
            else
              wrongLiteral result "an integer"
              break
    | .width => do
      -- §450
      expect (← pop) .string (pushInteger 0) fun (text, _) => do
        reserveBuffer text.size
        let { value, mismatches } := widthOf text
        reportMismatches text mismatches
        pushInteger (.ofNat value)
    | .write => do expect (← pop) .string (pure ()) fun (text, _) => write text

/-! ## Commands that execute a function (§296–§306, §316, §317) -/

/-- §317. Checks that the stack is empty after a function has been executed. -/
private def checkStack : BibM Unit := do
  let { stack, .. } ← get
  unless stack.isEmpty do
    print [s!"ptr={stack.size}, stack=\n"]
    popAndPrintAll
    executionError ["---the literal stack isn't empty"]

/-- §296. Executes a function that can use no entry. -/
def executeOnce (function : Nat) : BibM Unit := do
  modify ({ · with stack := #[], entry? := none })
  execute function
  checkStack

/-- §297, §298. Executes a function for each entry, in the order they are sorted in or the other way round. -/
def executeForAll (function : Nat) (isReversed : Bool) : BibM Unit := do
  modify ({ · with stack := #[] })
  let { sorted, citeCount, .. } ← get
  for k in [0:citeCount] do
    -- If the databases have not been read, because the style makes a mistake, BibTeX takes the first entry each time.
    let entry := sorted[if isReversed then citeCount - 1 - k else k]?.getD 0
    modify ({ · with entry? := some entry })
    execute function
    checkStack

/-- §301 -/
private partial def isLess (a b : ByteArray) (k : Nat := 0) : Option Bool :=
  if h : k < a.size ∧ k < b.size then
    if a[k] == b[k] then isLess a b (k + 1) else some (a[k] < b[k])
  else if a.size == b.size then none
  else some (a.size < b.size)

/-- §299–§306. Sorts the entries by their variable `sort.key$`. Those for which it is the same stay in the order of the
citations. -/
def sortEntries : BibM Unit :=
  modify fun state =>
    let keys := state.entries.map (·.strings[sortKey]?.getD .empty)
    { state with sorted := state.sorted.qsort fun a b => (isLess keys[a]! keys[b]!).getD (a < b) }

end Bib
