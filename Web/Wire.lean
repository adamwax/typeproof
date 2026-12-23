/-!
The byte format shared by `Web.Event` and `Web.Command`, which `shim/wire.js` also implements.

Whole numbers are LEB128 and signed ones are zigzag first. Floats are eight little-endian bytes.
Strings, byte arrays, and arrays start with their length. An optional value starts with one byte,
0 or 1. A constructor is its position in the type, as one byte, followed by its fields in order.

Writing and reading are separate classes so that the browser build carries only the half it uses.
-/

namespace Web

/-- Appends a value to a buffer. -/
class Emit (α : Type) where
  emit : α → ByteArray → ByteArray

/-- Reads from a position in a buffer and returns the position after the value. -/
def Parser (α : Type) := ByteArray → Nat → Option (α × Nat)

class Parse (α : Type) where
  parse : Parser α

export Emit (emit)
export Parse (parse)

namespace Parser

@[always_inline]
instance : Monad Parser where
  pure value := fun _ position => some (value, position)
  bind parser next := fun bytes position =>
    match parser bytes position with
    | none => none
    | some (value, position) => next value bytes position

@[always_inline, inline]
def fail {α : Type} : Parser α :=
  fun _ _ => none

@[always_inline, inline]
def ofOption {α : Type} (value : Option α) : Parser α :=
  fun _ position => value.map (·, position)

def byte : Parser UInt8 := fun bytes position =>
  if h : position < bytes.size then some (bytes[position], position + 1) else none

def nat : Parser Nat := fun bytes position =>
  if h : position < bytes.size then
    let byte := bytes[position].toNat
    if byte < 128 then
      some (byte, position + 1)
    else
      match nat bytes (position + 1) with
      | none => none
      | some (high, position) => some (byte - 128 + 128 * high, position)
  else
    none
termination_by bytes position => bytes.size - position

def int : Parser Int := do
  let n ← nat
  return if n % 2 = 0 then .ofNat (n / 2) else .negSucc (n / 2)

def bool : Parser Bool := do
  match ← byte with
  | 0 => return false
  | 1 => return true
  | _ => fail

def float : Parser Float := fun bytes position =>
  if h : position + 8 ≤ bytes.size then
    let bits :=
      bytes[position].toUInt64 |||
      bytes[position + 1].toUInt64 <<< 8 |||
      bytes[position + 2].toUInt64 <<< 16 |||
      bytes[position + 3].toUInt64 <<< 24 |||
      bytes[position + 4].toUInt64 <<< 32 |||
      bytes[position + 5].toUInt64 <<< 40 |||
      bytes[position + 6].toUInt64 <<< 48 |||
      bytes[position + 7].toUInt64 <<< 56
    some (Float.ofBits bits, position + 8)
  else
    none

def bytes : Parser ByteArray := do
  let size ← nat
  fun bytes position =>
    if position + size ≤ bytes.size then
      some (bytes.extract position (position + size), position + size)
    else
      none

def string : Parser String := do
  ofOption (String.fromUTF8? (← bytes))

/-- Reads one of `values` by its position among them. -/
@[specialize]
def oneOf {α : Type} (values : Array α) : Parser α := do
  ofOption values[(← byte).toNat]?

@[specialize]
def option {α : Type} (parser : Parser α) : Parser (Option α) := do
  if ← bool then return some (← parser) else return none

@[specialize]
def array {α : Type} (parser : Parser α) : Parser (Array α) := do
  go (← nat) #[]
where
  go : Nat → Array α → Parser (Array α)
    | 0, values => return values
    | count + 1, values => do go count (values.push (← parser))

end Parser

instance : Parse UInt8 := ⟨.byte⟩
instance : Parse Nat := ⟨.nat⟩
instance : Parse Int := ⟨.int⟩
instance : Parse Bool := ⟨.bool⟩
instance : Parse Float := ⟨.float⟩
instance : Parse ByteArray := ⟨.bytes⟩
instance : Parse String := ⟨.string⟩

instance {α : Type} [Parse α] : Parse (Option α) := ⟨.option parse⟩
instance {α : Type} [Parse α] : Parse (Array α) := ⟨.array parse⟩

instance {α β : Type} [Parse α] [Parse β] : Parse (α × β) where
  parse := return (← parse, ← parse)

def emitNat (n : Nat) (out : ByteArray) : ByteArray :=
  if n < 128 then
    out.push n.toUInt8
  else
    emitNat (n / 128) (out.push (n % 128 + 128).toUInt8)

def emitFloat (value : Float) (out : ByteArray) : ByteArray :=
  let bits := value.toBits
  out
    |>.push bits.toUInt8
    |>.push (bits >>> 8).toUInt8
    |>.push (bits >>> 16).toUInt8
    |>.push (bits >>> 24).toUInt8
    |>.push (bits >>> 32).toUInt8
    |>.push (bits >>> 40).toUInt8
    |>.push (bits >>> 48).toUInt8
    |>.push (bits >>> 56).toUInt8

def emitBytes (bytes out : ByteArray) : ByteArray :=
  emitNat bytes.size out ++ bytes

instance : Emit UInt8 := ⟨fun byte out => out.push byte⟩
instance : Emit Nat := ⟨emitNat⟩
instance : Emit Bool := ⟨fun value out => out.push (if value then 1 else 0)⟩
instance : Emit Float := ⟨emitFloat⟩
instance : Emit ByteArray := ⟨emitBytes⟩
instance : Emit String := ⟨fun text => emitBytes text.toUTF8⟩

instance : Emit Int where
  emit
    | .ofNat n => emitNat (2 * n)
    | .negSucc n => emitNat (2 * n + 1)

section

variable {α β : Type} [Emit α] [Emit β]

instance : Emit (Option α) where
  emit
    | none, out => out.push 0
    | some value, out => emit value (out.push 1)

instance : Emit (Array α) where
  emit values out := values.foldl (fun out value => emit value out) (emitNat values.size out)

instance : Emit (α × β) where
  emit pair out := emit pair.2 (emit pair.1 out)

end

namespace Wire

def encode {α : Type} [Emit α] (value : α) : ByteArray :=
  emit value ByteArray.empty

/-- Fails unless the value uses every byte. -/
def decode {α : Type} [Parse α] (bytes : ByteArray) : Option α :=
  match parse bytes 0 with
  | some (value, stop) => if stop = bytes.size then some value else none
  | none => none

end Wire

end Web
