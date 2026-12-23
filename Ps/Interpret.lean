import Ps.Operators.CidInit
import Ps.Operators.Device
import Ps.Operators.Marks

/-! Running a PostScript program. -/

namespace Ps

/-- Everything that `systemdict` holds operators for. `names` are those of all operators. -/
def systemOperators (names : Array String) : Array Operator :=
  arithmetic ++ comparing ++ stacking ++ typing names ++ composite ++ control names ++ filing
    ++ coordinates ++ settings ++ mixing ++ making ++ deviceColors ++ painting ++ fonts ++ showing ++ picturing ++ coloring ++ device ++ marking

/-- The names of all operators. Those of `CIDInit` come last. -/
def operatorNames : Array String := (systemOperators #[] ++ cidInit).map (·.name)

def operators : Array Operator := systemOperators operatorNames ++ cidInit

/-- The operators that the interpreter runs itself, so that a procedure which ends in one of them does not nest. -/
def execNumber : Nat := (operatorNames.idxOf? "exec").getD 0
def ifNumber : Nat := (operatorNames.idxOf? "if").getD 0
def ifElseNumber : Nat := (operatorNames.idxOf? "ifelse").getD 0

/-- Lets the handler that `errordict` has for an error deal with it. -/
def handleError (run : Run) (name : String) (command : Value) : M Unit := do
  push command
  match ← entry? Machine.errorDict name with
  | some handler => run handler
  | none =>
    push (.name (← intern name) false)
    settleError operatorNames

mutual

/-- Runs a value as if it had been met in a program without being put off. `level` says how deeply it is nested. -/
partial def exec (level : Nat) (value : Value) : M Unit := do
  match value with
  | .array span true => call level span
  | .name name true => execName level name
  | .operator number => execOperator level number
  | .file number true => runFile level number
  | .string span true =>
    let number ← newFile { data := ← bytesOf span }
    runFile level number
  | value => push value

/-- Runs an operator, whose operands come back if it fails. -/
partial def execOperator (level number : Nat) : M Unit := fun s =>
  let depth := s.depth
  let outcome := match (operators.getD number default).action with
    | .plain action => action s
    | .calling action => action (within level number) s
  match outcome with
  | .error (.error name) s => handleError (exec level) name (.operator number) (s.withDepth depth)
  | outcome => outcome

/-- Runs a value for an operator. Errors in it have been dealt with there, unless it was too deeply nested for that. -/
partial def within (level number : Nat) (value : Value) : M Unit := fun s =>
  match exec level value s with
  | .error (.error name) s => handleError (exec level) name (.operator number) s
  | outcome => outcome

partial def execName (level : Nat) (name : Name) : M Unit := fun s =>
  match s.lookup? name with
  | some value => exec level value s
  | none => handleError (exec level) "undefined" (.name name true) s

/-- Runs a procedure one level deeper. -/
partial def call (level : Nat) (procedure : Span) : M Unit := do
  if level ≥ Machine.mostLevels then fail "execstackoverflow" else steps (level + 1) (← items procedure) 0

/-- Runs the steps of a procedure from one of them on. The last one takes the place of the procedure. -/
partial def steps (level : Nat) (code : Array Value) (index : Nat) : M Unit := do
  if h : index < code.size then
    spend 1
    match code[index] with
    | .name name true =>
      match (← get).lookup? name with
      | some (.operator number) =>
        match ← perform level number with
        | none => steps level code (index + 1)
        | some procedure =>
          if index + 1 == code.size then steps level (← items procedure) 0
          else
            call level procedure
            steps level code (index + 1)
      | some (.array procedure true) =>
        if index + 1 == code.size then steps level (← items procedure) 0
        else
          call level procedure
          steps level code (index + 1)
      | some value =>
        exec level value
        steps level code (index + 1)
      | none =>
        handleError (exec level) "undefined" (.name name true)
        steps level code (index + 1)
    | .operator number =>
      match ← perform level number with
      | none => steps level code (index + 1)
      | some procedure =>
        if index + 1 == code.size then steps level (← items procedure) 0
        else
          call level procedure
          steps level code (index + 1)
    | value =>
      push value
      steps level code (index + 1)

/-- Runs an operator, except that `if` and `ifelse` only return the procedure that comes next, if there is one. -/
partial def perform (level number : Nat) : M (Option Span) := do
  if number == ifElseNumber || number == ifNumber then
    let s ← get
    let operand (place : Nat) : Value := s.stack.getD (s.depth - 1 - place) .null
    let count := if number == ifElseNumber then 3 else 2
    if s.depth ≥ count then
      if let .bool condition := operand (count - 1) then
        if let .array first _ := operand (count - 2) then
          if let .array last _ := operand 0 then
            drop count
            return if condition then some first else if count == 3 then some last else none
  execOperator level number
  return none

/-- Runs what a file holds. -/
partial def runFile (level number : Nat) : M Unit := do
  if (← get).running.size ≥ 100 then handleError (exec level) "limitcheck" (.file number true)
  else
    modify fun s => { s with running := s.running.push number }
    runObjects level number
    modify fun s => { s with running := s.running.pop }

partial def runObjects (level number : Nat) : M Unit := do
  if !(← fileAt number).isOpen then return
  spend 1
  let item ← fun s =>
    match readObject? (exec level) number s with
    | .ok value s => .ok value s
    | .error (.error name) s =>
      match handleError (exec level) name (.file number true) s with
      | .ok _ s => .ok (some .null) s
      | .error signal s => .error signal s
    | .error signal s => .error signal s
  match item with
  | none => closeFile number
  | some value =>
    match value with
    | .array .. => push value
    | .name name true => execName level name
    | value => push value
    runObjects level number

end

end Ps
