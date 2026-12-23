import Std.Data.HashMap
import Ps.Name

/-! What PostScript programs work with. Arrays, strings, and dictionaries lie in the machine's memory, where a value only
names their place, so that everyone who has it sees it change. -/

namespace Ps

/-- A stretch of an array or of a string. -/
structure Span where
  block : Nat := 0
  start : Nat := 0
  length : Nat := 0
  /-- Whether `bind` leaves the procedure alone that this is. -/
  isBound : Bool := false
deriving Repr, Inhabited

/-- Whether two stretches are the same place. -/
instance : BEq Span where
  beq x y := x.block == y.block && x.start == y.start && x.length == y.length

inductive Value where
  | null
  | mark
  | bool (value : Bool)
  | int (value : Int)
  | real (value : Float)
  | name (name : Name) (isExecutable : Bool)
  | string (span : Span) (isExecutable : Bool)
  | array (span : Span) (isExecutable : Bool)
  | dict (block : Nat)
  | operator (number : Nat)
  | file (number : Nat) (isExecutable : Bool)
  | save (level : Nat)
  /-- What a font is known by in the `FID` entry of its dictionary. -/
  | fontId (number : Nat)
  /-- A graphics state that a program keeps. -/
  | graphics (number : Nat)
deriving Inhabited

/-- PostScript's reals have single precision, and loops that count with them depend on it. -/
@[inline] def Value.ofFloat (value : Float) : Value := .real value.toFloat32.toFloat

def smallestInt : Int := -2147483648
def largestInt : Int := 2147483647

/-- Whether an integer object can hold a number. -/
def fitsInt (value : Int) : Bool := smallestInt ≤ value && value ≤ largestInt

/-- An integer object, or a real one where the number is too large for that. -/
@[inline] def Value.ofInt (value : Int) : Value :=
  if fitsInt value then .int value else .ofFloat (.ofInt value)

namespace Value

@[inline] def toFloat? : Value → Option Float
  | .int value => some (.ofInt value)
  | .real value => some value
  | _ => none

def isComposite : Value → Bool
  | .string .. | .array .. | .dict _ | .graphics _ => true
  | _ => false

/-- Dictionaries are searched by one number for each key. Its lowest three bits say what the key is. -/
def ofKey (key : Nat) : Value :=
  let rest := key / 8
  match key % 8 with
  | 0 => .name rest false
  | 1 => .int (if rest % 2 == 0 then rest / 2 else -((rest + 1) / 2 : Nat))
  | 2 => .bool (rest == 1)
  | 3 => .real (.ofBits (.ofNat rest))
  | 4 => .dict rest
  | 5 => .operator rest
  | 6 => .array { block := rest / 2 ^ 65, start := rest / 2 ^ 33 % 2 ^ 32, length := rest / 2 % 2 ^ 32 } (rest % 2 == 1)
  | _ =>
    match rest % 4 with
    | 0 => .file (rest / 4) false
    | 1 => .fontId (rest / 4)
    | 2 => .graphics (rest / 4)
    | _ => .mark

def intKey (value : Int) : Nat :=
  (if value ≥ 0 then 2 * value.toNat else 2 * value.natAbs - 1) * 8 + 1

/-- The number by which a dictionary finds a value. Strings have to be turned into names first, and null is no key. -/
def toKey? : Value → Option Nat
  | .name letters _ => some (letters * 8)
  | .int value => some (intKey value)
  | .bool value => some (value.toNat * 8 + 2)
  | .real value =>
    if value == value.floor && value.abs < 1e9 then some (intKey value.toInt64.toInt) else some (value.toBits.toNat * 8 + 3)
  | .dict block => some (block * 8 + 4)
  | .operator number => some (number * 8 + 5)
  | .array span isExecutable =>
    some ((((span.block * 2 ^ 32 + span.start) * 2 ^ 32 + span.length) * 2 + isExecutable.toNat) * 8 + 6)
  | .file number _ => some (number * 32 + 7)
  | .fontId number => some ((number * 4 + 1) * 8 + 7)
  | .graphics number => some ((number * 4 + 2) * 8 + 7)
  | .mark => some (3 * 8 + 7)
  | .save _ | .string .. | .null => none

end Value

structure Dict where
  entries : Std.HashMap Nat Value := {}
  /-- How many entries the program asked for. Dictionaries grow past it. -/
  capacity : Nat := 0
deriving Inhabited

/-- Whether bytes separate tokens in PostScript as they do in PDF. -/
def isSpace (byte : UInt8) : Bool := Pdf.Syntax.isSpace byte

end Ps
