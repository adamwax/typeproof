namespace Pdf

/-- The number `mantissa / 10 ^ places`, which is how PDF writes numbers and all it can write. -/
structure Decimal where
  mantissa : Int
  places : Nat
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

namespace Decimal

instance : OfScientific Decimal where
  ofScientific mantissa negative exponent :=
    if negative then ⟨mantissa, exponent⟩ else ⟨mantissa * 10 ^ exponent, 0⟩

/-- `numerator / denominator` to the nearest `places` decimal places, halves away from zero. -/
def ofRatio (numerator : Int) (denominator places : Nat) : Decimal :=
  let scaled := numerator.natAbs * 10 ^ places
  let rounded : Int := (2 * scaled + denominator) / (2 * denominator)
  { mantissa := if numerator < 0 then -rounded else rounded, places }

def powersOfTen : FloatArray :=
  ⟨.ofFn (n := 23) fun power => (10 ^ power.val : Nat).toFloat⟩

def toFloat (value : Decimal) : Float :=
  let magnitude := value.mantissa.natAbs
  let result :=
    if h : value.places < powersOfTen.size then
      if magnitude < 2 ^ 53 then magnitude.toUInt64.toFloat / powersOfTen[value.places]
      else .ofScientific magnitude true value.places
    else .ofScientific magnitude true value.places
  if value.mantissa < 0 then -result else result

end Decimal

mutual

/-- A PDF object. Bytes of a name above 127 are kept as the characters of the same number. -/
inductive Object where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | real (value : Decimal)
  | string (bytes : ByteArray)
  | name (name : String)
  | array (items : Array Object)
  | dict (dict : Dict)
  | ref (number generation : Nat)
  /-- `data` is as the file holds it, before any filter that `dict` names is undone. -/
  | stream (dict : Dict) (data : ByteArray)

structure Dict where
  entries : Array (String × Object)

end

deriving instance BEq, Hashable for Object, Dict

instance : Inhabited Object := ⟨.null⟩

namespace Dict

def empty : Dict := ⟨#[]⟩

instance : Inhabited Dict := ⟨empty⟩
instance : EmptyCollection Dict := ⟨empty⟩

def isEmpty (dict : Dict) : Bool := dict.entries.isEmpty

def contains (dict : Dict) (key : String) : Bool :=
  dict.entries.any (·.1 == key)

/-- The value of `key`. Where a file gives it more than once, the last one counts. -/
def find? (dict : Dict) (key : String) : Option Object :=
  dict.entries.findSomeRev? fun (name, value) => if name == key then some value else none

/-- The value of `key`, or `null` where PDF treats a missing entry as one. -/
def get (dict : Dict) (key : String) : Object :=
  (dict.find? key).getD .null

def insert (dict : Dict) (key : String) (value : Object) : Dict :=
  ⟨(dict.entries.filter (·.1 != key)).push (key, value)⟩

/-- Adds the entries of `others` whose keys are not here yet. -/
def merge (dict others : Dict) : Dict :=
  others.entries.foldl (init := dict) fun dict (key, value) =>
    if dict.contains key then dict else ⟨dict.entries.push (key, value)⟩

def map (dict : Dict) (f : Object → Object) : Dict :=
  ⟨dict.entries.map fun (key, value) => (key, f value)⟩

def without (dict : Dict) (keys : List String) : Dict :=
  ⟨dict.entries.filter fun (key, _) => !keys.contains key⟩

/-- The entries with these keys. -/
def only (dict : Dict) (keys : List String) : Dict :=
  ⟨dict.entries.filter fun (key, _) => keys.contains key⟩

end Dict

namespace Object

instance (value : Nat) : OfNat Object value := ⟨.int value⟩
instance : Coe Int Object := ⟨.int⟩
instance : Coe Nat Object := ⟨fun value => .int value⟩
instance : Coe Decimal Object := ⟨.real⟩

/-- The dictionary itself, or a stream's. -/
def toDict : Object → Dict
  | .dict entries => entries
  | .stream entries _ => entries
  | _ => {}

def toInt? : Object → Option Int
  | .int value => some value
  | .real value => some (value.mantissa / 10 ^ value.places)
  | _ => none

def toNat? (object : Object) : Option Nat :=
  object.toInt?.bind fun value => if value < 0 then none else some value.toNat

def toFloat? : Object → Option Float
  | .int value => some (Decimal.toFloat ⟨value, 0⟩)
  | .real value => some value.toFloat
  | _ => none

def toName? : Object → Option String
  | .name text => some text
  | _ => none

def isTrue : Object → Bool
  | .bool value => value
  | _ => false

def toItems : Object → Array Object
  | .array items => items
  | _ => #[]

def toBytes? : Object → Option ByteArray
  | .string bytes => some bytes
  | _ => none

end Object

/-- The `hash` of the data that a stream leaves out because another file has it, as `Whole.copy` writes it. -/
def Dict.same? (dict : Dict) : Option UInt64 := (dict.get "Same").toNat?.map (·.toUInt64)

end Pdf
