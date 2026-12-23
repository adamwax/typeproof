import Ps.File

/-! Operators on the stack, on numbers, and on the types of things. -/

namespace Ps

inductive Action where
  | plain (action : M Unit)
  /-- Gets the interpreter for running what it finds on the stack. -/
  | calling (action : Run → M Unit)

instance : Inhabited Action := ⟨.plain (fail "undefined")⟩

/-- What a name in `systemdict` does. -/
structure Operator where
  name : String
  action : Action
deriving Inhabited

def plain (name : String) (action : M Unit) : Operator := { name, action := .plain action }

def calling (name : String) (action : Run → M Unit) : Operator := { name, action := .calling action }

/-! ## Writing numbers -/

/-- The digits of a positive number to so many places, and the power of ten of the first one. -/
def significant (value : Float) (places : Nat) : Nat × Int :=
  let power : Int := value.log10.floor.toInt64.toInt
  let shift : Int := places - 1 - power
  let scaled := if shift ≥ 0 then value * (10 : Float).pow (.ofInt shift) else value / (10 : Float).pow (.ofInt (-shift))
  let digits := scaled.round.toUInt64.toNat
  if digits ≥ 10 ^ places then (digits / 10, power + 1)
  else if digits < 10 ^ (places - 1) then ((scaled * 10).round.toUInt64.toNat, power - 1)
  else (digits, power)

/-- Writes a number as C's `%g` does. -/
def showDigits (value : Float) (places : Nat) : String :=
  let sign := if value < 0 then "-" else ""
  if value == 0 then "0"
  else if value.isNaN then "nan"
  else if value.isInf then sign ++ "inf"
  else
    let (digits, power) := significant value.abs places
    let text := (toString digits).dropEndWhile '0' |>.toString
    let withPoint (whole part : String) : String := if part.isEmpty then whole else whole ++ "." ++ part
    let body :=
      if power < -4 || power ≥ places then
        let exponent := toString power.natAbs
        withPoint (text.take 1).toString (text.drop 1).toString ++ (if power < 0 then "e-" else "e+")
          ++ (if exponent.length < 2 then "0" else "") ++ exponent
      else if power < 0 then "0." ++ "".pushn '0' (power.natAbs - 1) ++ text
      else
        let whole := power.toNat + 1
        withPoint ((text.take whole).toString ++ "".pushn '0' (whole - text.length)) (text.drop whole).toString
    sign ++ body

/-- Writes a real number with six digits, in a way that tells it from an integer. -/
def showReal (value : Float) : String :=
  let text := showDigits value 6
  if text.any fun letter => letter == '.' || letter == 'e' || letter == 'n' then text else text ++ ".0"

/-- The text that `cvs` makes of a value. -/
def showValue (operators : Array String) (value : Value) : M ByteArray := do
  match value with
  | .bool value => return (toString value).toUTF8
  | .int value => return (toString value).toUTF8
  | .real value => return (showReal value).toUTF8
  | .name name _ => return (← get).memory.names.bytes name
  | .string span _ => bytesOf span
  | .operator number => return (operators.getD number "").toUTF8
  | _ => return "--nostringval--".toUTF8

/-! ## Arithmetic -/

/-- A real number as an object, unless it is too large for one. -/
@[inline] def finite (value : Float) : M Value := do
  let value := value.toFloat32
  if value.isFinite then return .real value.toFloat else fail "undefinedresult"

@[inline] def binary (onInts : Int → Int → Value) (onReals : Float → Float → Float) : M Unit := do
  let y ← peek 0
  let x ← peek 1
  match x, y with
  | .int x, .int y => replace 2 (onInts x y)
  | .real x, .real y => replace 2 (← finite (onReals x y))
  | .int x, .real y => replace 2 (← finite (onReals (.ofInt x) y))
  | .real x, .int y => replace 2 (← finite (onReals x (.ofInt y)))
  | _, _ => fail "typecheck"

/-- Leaves the first of two numbers if it stands in some order to the second, and the second otherwise. -/
@[inline] def choose (isFirst : Float → Float → Bool) : M Unit := do
  let y ← peek 0
  let x ← peek 1
  if !x.isNumber || !y.isNumber then fail "typecheck"
  replace 2 (if isFirst x.asFloat y.asFloat then x else y)

@[inline] def unary (onInt : Int → Value) (onReal : Float → Float) : M Unit := do
  match ← peek with
  | .int x => replace 1 (onInt x)
  | .real x => replace 1 (.ofFloat (onReal x))
  | _ => fail "typecheck"

@[inline] def binaryInt (operation : Int → Int → M Int) : M Unit := do
  let .int y ← peek 0 | fail "typecheck"
  let .int x ← peek 1 | fail "typecheck"
  replace 2 (.ofInt (← operation x y))

def degree : Float := 3.141592653589793 / 180

/-- The sine of an angle in degrees, exact where it is 0, 1, or -1. -/
def sine (angle : Float) : Float :=
  let turns := angle / 90
  if turns == turns.floor && turns.abs < 1e15 then
    match turns.toInt64.toInt % 4 with
    | 0 | 2 => 0
    | 1 => 1
    | _ => -1
  else (angle * degree).sin

def arcTangent (y x : Float) : M Float := do
  if y == 0 && x == 0 then fail "undefinedresult"
  let angle := Float.atan2 y x / degree
  return if angle < 0 then angle + 360 else angle

/-- Turns a sine or a cosine back into its angle. -/
def angleOf (inverse : Float → Float) : M Unit := do
  let ratio ← popFloat
  if ratio.abs > 1 then fail "rangecheck"
  pushReal (inverse ratio / degree)

def truncate (value : Float) : Float := if value < 0 then value.ceil else value.floor

/-- An integer that a real number stands for, if there is one that large. -/
def toInteger (value : Float) : M Int := do
  let whole := truncate value
  if whole ≥ -2147483648 && whole ≤ 2147483647 then return whole.toInt64.toInt else fail "rangecheck"

/-- The number that a string spells. -/
def numberIn (span : Span) : M Value := do
  let bytes ← bytesOf span
  match (Scanner.next bytes 0).1 with
  | .number value => return value
  | _ => fail "syntaxerror"

partial def toNumber (value : Value) : M Value := do
  match value with
  | .int _ | .real _ => return value
  | .string span _ => numberIn span
  | _ => fail "typecheck"

/-- One step of the generator that Park and Miller proposed. -/
def nextRandom (state : UInt32) : UInt32 :=
  (state.toUInt64 * 16807 % 2147483647).toUInt32

def arithmetic : Array Operator := #[
  plain "add" (binary (.ofInt <| · + ·) (· + ·)),
  plain "sub" (binary (.ofInt <| · - ·) (· - ·)),
  plain "mul" (binary (.ofInt <| · * ·) (· * ·)),
  plain "div" do
    let y ← peek 0
    let x ← peek 1
    if !x.isNumber || !y.isNumber then fail "typecheck"
    replace 2 (← finite (x.asFloat / y.asFloat)),
  plain "idiv" (binaryInt fun x y => do if y == 0 then fail "undefinedresult" else return x.tdiv y),
  plain "mod" (binaryInt fun x y => do if y == 0 then fail "undefinedresult" else return x.tmod y),
  plain "neg" (unary (fun x => .ofInt (-x)) (-·)),
  plain "abs" (unary (fun x => .ofInt x.natAbs) (·.abs)),
  plain "ceiling" (unary .int (·.ceil)),
  plain "floor" (unary .int (·.floor)),
  plain "round" (unary .int fun x => (x + 0.5).floor),
  plain "truncate" (unary .int truncate),
  plain "max" (choose (· ≥ ·)),
  plain "min" (choose (· ≤ ·)),
  plain "sqrt" do
    let x ← popFloat
    if x < 0 then fail "rangecheck"
    pushReal x.sqrt,
  plain "exp" do
    let power ← popFloat
    let base ← popFloat
    push (← finite (base.pow power)),
  plain "ln" do
    let x ← popFloat
    if x ≤ 0 then fail "rangecheck"
    pushReal x.log,
  plain "log" do
    let x ← popFloat
    if x ≤ 0 then fail "rangecheck"
    pushReal x.log10,
  plain "sin" do pushReal (sine (← popFloat)),
  plain "cos" do pushReal (sine ((← popFloat) + 90)),
  plain "atan" do
    let x ← popFloat
    let y ← popFloat
    pushReal (← arcTangent y x),
  plain "arcsin" (angleOf (·.asin)),
  plain "arccos" (angleOf (·.acos)),
  plain "rand" do
    setSeed (nextRandom (← get).around.random)
    pushInt (← get).around.random.toNat,
  plain "srand" do
    let seed ← popInt
    setSeed (if seed < 1 then 1 + (-seed) % 2147483646 else min seed 2147483646).toNat.toUInt32,
  plain "rrand" do pushInt (← get).around.random.toNat,
  plain "cvi" do
    match ← toNumber (← pop) with
    | .real value => pushInt (← toInteger value)
    | value => push value,
  plain "cvr" do
    match ← toNumber (← pop) with
    | .int value => pushReal (.ofInt value)
    | value => push value]
where
  setSeed (random : UInt32) : M Unit := modify fun s => s.withAround fun around => { around with random }

/-! ## Comparing -/

/-- Whether two values are the same number, spell the same, or are the same thing. -/
def areEqual (x y : Value) : M Bool := do
  match x, y with
  | .int x, .int y => return x == y
  | .int x, .real y => return .ofInt x == y
  | .real x, .int y => return x == .ofInt y
  | .real x, .real y => return x == y
  | .name x _, .name y _ => return x == y
  | .name x _, .string y _ => return (← get).memory.names.bytes x == (← bytesOf y)
  | .string x _, .name y _ => return (← get).memory.names.bytes y == (← bytesOf x)
  | .string x _, .string y _ => return x == y || (x.length == y.length && (← bytesOf x) == (← bytesOf y))
  | .bool x, .bool y => return x == y
  | .null, .null | .mark, .mark => return true
  | .array x _, .array y _ => return x == y || (x.length == 0 && y.length == 0)
  | .dict x, .dict y => return x == y
  | .operator x, .operator y => return x == y
  | .file x _, .file y _ => return x == y
  | .save x, .save y => return x == y
  | .fontId x, .fontId y => return x == y
  | .graphics x, .graphics y => return x == y
  | _, _ => return false

/-- Which of two strings comes first, byte by byte. -/
def compareBytes (x y : ByteArray) : Ordering := Id.run do
  for index in [0:min x.size y.size] do
    let order := compare (x.get! index) (y.get! index)
    if order != .eq then return order
  return compare x.size y.size

@[inline] def comparison (onFloats : Float → Float → Bool) (onOrder : Ordering → Bool) : M Unit := do
  let y ← peek 0
  let x ← peek 1
  match x, y with
  | .int x, .int y => replace 2 (.bool (onOrder (compare x y)))
  | .real x, .real y => replace 2 (.bool (onFloats x y))
  | .int x, .real y => replace 2 (.bool (onFloats (.ofInt x) y))
  | .real x, .int y => replace 2 (.bool (onFloats x (.ofInt y)))
  | .string x _, .string y _ => replace 2 (.bool (onOrder (compareBytes (← bytesOf x) (← bytesOf y))))
  | _, _ => fail "typecheck"

/-- An operator on truth values or on the 32 bits of an integer. -/
@[inline] def logic (onBools : Bool → Bool → Bool) (onBits : UInt32 → UInt32 → UInt32) : M Unit := do
  let y ← peek 0
  let x ← peek 1
  match x, y with
  | .bool x, .bool y => replace 2 (.bool (onBools x y))
  | .int x, .int y => replace 2 (.int (onBits (.ofInt x) (.ofInt y)).toInt32.toInt)
  | _, _ => fail "typecheck"

def comparing : Array Operator := #[
  plain "eq" do
    let y ← pop
    let x ← pop
    pushBool (← areEqual x y),
  plain "ne" do
    let y ← pop
    let x ← pop
    pushBool !(← areEqual x y),
  plain "gt" (comparison (· > ·) (· == .gt)),
  plain "ge" (comparison (· ≥ ·) (· != .lt)),
  plain "lt" (comparison (· < ·) (· == .lt)),
  plain "le" (comparison (· ≤ ·) (· != .gt)),
  plain "and" (logic (· && ·) (· &&& ·)),
  plain "or" (logic (· || ·) (· ||| ·)),
  plain "xor" (logic (· != ·) (· ^^^ ·)),
  plain "not" do
    match ← peek with
    | .bool value => replace 1 (.bool !value)
    | .int value => replace 1 (.int (-value - 1))
    | _ => fail "typecheck",
  plain "bitshift" do
    let shift ← popInt
    let bits : UInt32 := .ofInt (← popInt)
    let shifted :=
      if shift.natAbs ≥ 32 then 0
      else if shift ≥ 0 then bits <<< shift.toNat.toUInt32
      else bits >>> shift.natAbs.toUInt32
    pushInt shifted.toInt32.toInt,
  plain "true" (pushBool true),
  plain "false" (pushBool false),
  plain "null" (push .null)]

/-! ## The stack -/

/-- How many operands lie above the last mark. -/
def countToMark : M Nat := fun s =>
  match go s.stack s.depth 0 with
  | some count => .ok count s
  | none => .error (.error "unmatchedmark") s
where
  go (stack : Array Value) : Nat → Nat → Option Nat
    | 0, _ => none
    | place + 1, count =>
      match stack.getD place .null with
      | .mark => some count
      | _ => go stack place (count + 1)

/-- The last `count` operands, the lowest first. -/
def top (count : Nat) : M (Array Value) := do
  let s ← get
  if s.depth < count then fail "stackunderflow"
  return s.stack.extract (s.depth - count) s.depth

/-- Turns the last `count` operands so that `shift` of them come from the top to the bottom. -/
def roll (count shift : Nat) : M Unit := do
  if shift != 0 then
    spend (count / 8)
    let values ← top count
    drop count
    for index in [0:count] do push (values.getD ((index + count - shift) % count) .null)

def stacking : Array Operator := #[
  plain "pop" drop,
  plain "exch" do
    let y ← peek 0
    let x ← peek 1
    replace 2 y
    push x,
  plain "dup" do push (← peek),
  plain "index" do
    let place ← popNat
    push (← peek place),
  plain "roll" do
    let shift ← popInt
    let count ← popNat
    if (← get).depth < count then fail "stackunderflow"
    if count > 0 then roll count (shift % count).toNat,
  plain "clear" (modify (·.withDepth 0)),
  plain "count" do pushInt (← get).depth,
  plain "mark" (push .mark),
  plain "cleartomark" do drop ((← countToMark) + 1),
  plain "counttomark" do pushInt (← countToMark)]

/-! ## Types -/

def typeName : Value → String
  | .null => "nulltype"
  | .mark => "marktype"
  | .bool _ => "booleantype"
  | .int _ => "integertype"
  | .real _ => "realtype"
  | .name .. => "nametype"
  | .string .. => "stringtype"
  | .array .. => "arraytype"
  | .dict _ => "dicttype"
  | .operator _ => "operatortype"
  | .file .. => "filetype"
  | .save _ => "savetype"
  | .fontId _ => "fonttype"
  | .graphics _ => "gstatetype"

def Value.isRunnable : Value → Bool
  | .name _ isExecutable | .string _ isExecutable | .array _ isExecutable | .file _ isExecutable => isExecutable
  | .operator _ => true
  | _ => false

def Value.withAttribute (value : Value) (isExecutable : Bool) : Value :=
  match value with
  | .name letters _ => .name letters isExecutable
  | .string span _ => .string span isExecutable
  | .array span _ => .array span isExecutable
  | .file number _ => .file number isExecutable
  | value => value

/-- Writes a number in a base from 2 to 36, as `cvrs` does. -/
def inRadix (value radix : Nat) : String :=
  .ofList ((digits value 64).reverse.map fun digit => .ofNat (if digit < 10 then 48 + digit else 55 + digit))
where
  digits (value : Nat) : (most : Nat) → List Nat
    | 0 => []
    | most + 1 => value % radix :: if value < radix then [] else digits (value / radix) most

/-- Writes text into a string on the stack, and leaves the part that it takes up. -/
def pushInto (span : Span) (text : ByteArray) : M Unit := do
  if text.size > span.length then fail "rangecheck"
  setBytes span 0 text
  push (.string { span with length := text.size } false)

def typing (operators : Array String) : Array Operator := #[
  plain "type" do push (.name (← intern (typeName (← pop))) true),
  plain "cvlit" do push ((← pop).withAttribute false),
  plain "cvx" do push ((← pop).withAttribute true),
  plain "xcheck" do pushBool (← pop).isRunnable,
  plain "executeonly" do discard peek,
  plain "noaccess" do discard peek,
  plain "readonly" do discard peek,
  plain "rcheck" do
    discard pop
    pushBool true,
  plain "wcheck" do
    discard pop
    pushBool true,
  plain "cvn" do
    let .string span isExecutable ← pop | fail "typecheck"
    let bytes ← bytesOf span
    push (.name (← internBytes bytes 0 bytes.size) isExecutable),
  plain "cvs" do
    let span ← popString
    pushInto span (← showValue operators (← pop)),
  plain "cvrs" do
    let span ← popString
    let radix ← popNat
    let value ← pop
    if radix < 2 || radix > 36 then fail "rangecheck"
    if radix == 10 then pushInto span (← showValue operators value)
    else
      let whole ← match value with
        | .int value => pure value
        | .real value => toInteger value
        | _ => fail "typecheck"
      pushInto span (inRadix (if whole < 0 then (whole + 2 ^ 32).toNat else whole.toNat) radix).toUTF8]

end Ps
