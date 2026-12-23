import Std.Data.HashMap

/-!
Calculations that could come out wrong on a 32-bit machine. The page runs them in the browser, the
test runs them natively, and both must arrive at the same lines.
-/

namespace Tests.Browser

/--
Numbers around the sizes at which the runtime stores them differently. `offset` is unknown until the
code runs, so that no compiler can do the calculations in advance.
-/
def naturals (offset : Nat) : Array Nat :=
  #[0, 1, 7, 30, 31, 32, 53, 63, 64, 100].flatMap fun power =>
    #[2 ^ (power + offset) - 1, 2 ^ (power + offset), 2 ^ (power + offset) + 1]

@[specialize]
def arithmetic {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Mod α] [Ord α] [BEq α] [ToString α]
    (a b : α) : String :=
  s!"{a} {b}: {a + b} {a - b} {a * b} {a / b} {a % b} {repr (compare a b)} {a == b}"

@[specialize]
def bits {α : Type} [AndOp α] [OrOp α] [XorOp α] [ShiftLeft α] [ShiftRight α] [ToString α]
    (a b : α) : String :=
  s!"{a} {b}: {a &&& b} {a ||| b} {a ^^^ b} {a <<< b} {a >>> b}"

def onPair (m n : Nat) : Array String := #[
  arithmetic m n,
  s!"{m &&& n} {m ||| n} {m ^^^ n} {m.gcd n}",
  arithmetic (m : Int) n, arithmetic (m : Int) (-n), arithmetic (-m : Int) n,
  arithmetic (-m : Int) (-n),
  s!"{(-m : Int).tdiv n} {(-m : Int).tmod n} {(-m : Int).fdiv n} {(-m : Int).fmod n}",
  arithmetic m.toUInt8 n.toUInt8, bits m.toUInt8 n.toUInt8,
  arithmetic m.toUInt16 n.toUInt16, bits m.toUInt16 n.toUInt16,
  arithmetic m.toUInt32 n.toUInt32, bits m.toUInt32 n.toUInt32,
  arithmetic m.toUInt64 n.toUInt64, bits m.toUInt64 n.toUInt64,
  arithmetic m.toInt32 n.toInt32, bits m.toInt32 n.toInt32,
  arithmetic m.toInt64 n.toInt64, bits m.toInt64 n.toInt64,
  arithmetic m.toFloat.toBits n.toFloat.toBits
]

def onFloat (x : Float) : String :=
  s!"{x} {x.toBits} {x.sqrt.toBits} {x.floor} {x.toUInt8} {x.toUInt16} {x.toUInt32} {x.toUInt64} \
    {x.toInt8} {x.toInt16} {x.toInt32} {x.toInt64} {x.toFloat32}"

def onNatural (n : Nat) : Array String := #[
  s!"{n.log2} {n <<< 33} {n >>> 33} {n ^ 3} {n.toDigits 16} {n.toSuperscriptString}",
  s!"{(-n : Int).natAbs} {(-n : Int).toNat} {(-n : Int) >>> 5} {(n : Int).toInt8}",
  s!"{(toString n).toNat?} {(toString (-n : Int)).toInt?} {hash n} {hash (-n : Int)}",
  s!"{#[10, 20, 30][n]?} {[10, 20, 30].drop n} {#[10, 20, 30].extract 1 n}",
  s!"{"a😀π".drop n} {"a😀π".take n} {(ByteArray.mk #[1, 2, 3]).extract 1 (n % 2 ^ 32)}",
  onFloat n.toFloat, onFloat (-n.toFloat / 3), onFloat (Float.ofScientific n true 7),
  onFloat (Float.ofScientific n false 5), onFloat (Float.ofInt (-n))
]

structure Mixed where
  name : String
  byte : UInt8
  letter : Char
  word : UInt32
  real : Float
  long : UInt64
  short : UInt16
  flag : Bool
deriving Repr, BEq, Inhabited

/-- The compiler lays this one out in advance. -/
def ready : Mixed :=
  { name := "ready", byte := 200, letter := '😀', word := 4000000000, real := 0.1
    long := 12345678901234567890, short := 60000, flag := true }

def onMixed (offset : Nat) : Array String :=
  let made := Array.range 5 |>.map fun index =>
    { ready with
      name := toString index
      word := ready.word + (index + offset).toUInt32
      long := ready.long + (index + offset).toUInt64
      real := ready.real + index.toFloat }
  (made.push ready).map (toString ∘ repr)

def onCollections (offset : Nat) : Array String :=
  let numbers := naturals offset
  let map : Std.HashMap String Nat := .ofArray (numbers.map fun n => (toString n, n))
  let words : Array UInt64 := numbers.map fun n => n.toUInt64 * 0x9e3779b97f4a7c15
  #[toString map.toArray, toString (words.qsort (· < ·)), toString (words.toList.mergeSort (· ≥ ·)),
    toString (numbers.map toString |>.map hash), toString (FloatArray.mk (numbers.map Nat.toFloat))]

/-- More arguments than a closure takes in one step. -/
def many (a b c d e f g h i j k l m n o p q r : Nat) : List Nat :=
  [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r]

def onClosures (offset : Nat) : Array String :=
  let partly := Array.range 3 |>.map fun n => many (n + offset) 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
  partly.map fun rest => toString (rest offset 17)

def failing (offset : Nat) : IO Nat := do
  if offset < 100 then throw <| .userError s!"thrown at {offset}"
  return offset

def onActions (offset : Nat) : IO (Array String) := do
  let caught ← try toString <$> failing offset catch error => pure (toString error)
  let task ← IO.asTask do return offset + 1
  let mapped ← IO.mapTask (t := task) fun result => return (← IO.ofExcept result) * 10
  let pure := (Task.spawn fun _ => offset + 5).map (· + 1)
  let lazy : Thunk Nat := .mk fun _ => offset + 9
  let random ← IO.getRandomBytes 300
  let started ← IO.monoNanosNow
  let clock ← IO.monoNanosNow
  return #[caught, s!"{← IO.ofExcept mapped.get} {pure.get} {lazy.get}",
    s!"{random.size} {decide (100 < random.toList.eraseDups.length)} {decide (started ≤ clock)}"]

def calculations (offset : Nat) : IO (Array String) := do
  let numbers := naturals offset
  let pairs := numbers.flatMap fun m => numbers.flatMap (onPair m)
  return pairs ++ numbers.flatMap onNatural ++ onMixed offset ++ onCollections offset ++
    onClosures offset ++ (← onActions offset)

end Tests.Browser
