import Pdf.File

namespace Pdf

namespace Calculator

/-- What one place of the stack holds for each of the points that are worked out together. Truth values are 1 and 0. -/
structure Column where
  values : FloatArray
  isBool : Bool := false
deriving Inhabited

/-- The value of a column that has the same one for every point. -/
def Column.same? (column : Column) : Option Float :=
  let first := column.values.get! 0
  if column.values.size.all fun index _ => column.values.get! index == first then some first else none

def constant (count : Nat) (value : Float) : FloatArray :=
  count.fold (init := .emptyWithCapacity count) fun _ _ values => values.push value

@[inline] def mapValues (f : Float → Float) (values : FloatArray) : FloatArray :=
  values.size.fold (init := values) fun index _ values => values.set! index (f (values.get! index))

/-- What an operator does to the stack, whose top is the end of the array. -/
abbrev Action := Array Column → Option (Array Column)

/-- The PostScript that a type 4 function may use. -/
inductive Step where
  | push (value : Float) (isBool : Bool)
  | apply (action : Action)
  | branch (whenTrue whenFalse : Array Step)
deriving Inhabited

def truncate (x : Float) : Float := if x < 0 then x.ceil else x.floor

/-- An operator on a number. -/
@[inline] def unary (f : Float → Float) : Action := fun stack => do
  let { values, isBool := false } ← stack.back? | none
  return stack.pop.push { values := mapValues f values }

/-- An operator on two numbers or two truth values. `gives` says which of these its result is, if it takes them. -/
@[inline] def binary (gives : (areBools : Bool) → Option Bool) (f : Float → Float → Float) : Action := fun stack => do
  let second ← stack.back?
  let first ← stack.pop.back?
  if first.isBool != second.isBool then none
  else
    let values := first.values.size.fold (init := first.values) fun index _ values =>
      values.set! index (f (values.get! index) (second.values.get! index))
    return stack.pop.pop.push { values, isBool := ← gives first.isBool }

@[inline] def arithmetic (f : Float → Float → Float) : Action :=
  binary (fun areBools => if areBools then none else some false) f

@[inline] def compare (holds : Float → Float → Bool) : Action :=
  binary (fun _ => some true) fun x y => if holds x y then 1 else 0

@[inline] def bitwise (onBits : Int64 → Int64 → Int64) : Action :=
  binary some fun x y => (onBits x.toInt64 y.toInt64).toFloat

/-- Turns the topmost `count` values by `shift` places. -/
def roll : Action := fun stack => do
  let shift ← (← stack.back?).same?
  let count ← (← stack.pop.back?).same?
  let rest := stack.pop.pop
  let count := count.toUInt64.toNat
  if rest.size < count then none
  else if count == 0 then return rest
  else
    let shift := shift.toInt64.toInt.emod count |>.toNat
    let base := rest.size - count
    return rest.extract 0 base ++ rest.extract (rest.size - shift) rest.size ++ rest.extract base (rest.size - shift)

def degrees (radians : Float) : Float := radians * 180 / 3.141592653589793

def radians (degrees : Float) : Float := degrees * 3.141592653589793 / 180

def action? : String → Option Action
  | "abs" => some (unary (·.abs))
  | "neg" => some (unary (- ·))
  | "ceiling" => some (unary (·.ceil))
  | "floor" => some (unary (·.floor))
  | "round" => some (unary fun x => (x + 0.5).floor)
  | "truncate" | "cvi" => some (unary truncate)
  | "cvr" => some (unary id)
  | "sqrt" => some (unary (·.sqrt))
  | "sin" => some (unary fun x => (radians x).sin)
  | "cos" => some (unary fun x => (radians x).cos)
  | "ln" => some (unary (·.log))
  | "log" => some (unary (·.log10))
  | "add" => some (arithmetic (· + ·))
  | "sub" => some (arithmetic (· - ·))
  | "mul" => some (arithmetic (· * ·))
  | "div" => some (arithmetic fun x y => if y == 0 then 0 else x / y)
  | "idiv" => some (arithmetic fun x y => if truncate y == 0 then 0 else truncate (truncate x / truncate y))
  | "mod" => some (arithmetic fun x y =>
    let y := truncate y
    if y == 0 then 0 else truncate x - y * truncate (truncate x / y))
  | "exp" => some (arithmetic (·.pow ·))
  | "atan" => some (arithmetic fun x y =>
    let angle := degrees (.atan2 x y)
    if angle < 0 then angle + 360 else angle)
  | "bitshift" => some (arithmetic fun x y =>
    let shift := y.toInt64
    (if shift < 0 then x.toInt64 >>> (-shift) else x.toInt64 <<< shift).toFloat)
  | "eq" => some (compare (· == ·))
  | "ne" => some (compare (· != ·))
  | "gt" => some (compare (· > ·))
  | "ge" => some (compare (· ≥ ·))
  | "lt" => some (compare (· < ·))
  | "le" => some (compare (· ≤ ·))
  | "and" => some (bitwise (· &&& ·))
  | "or" => some (bitwise (· ||| ·))
  | "xor" => some (bitwise (· ^^^ ·))
  | "not" => some fun stack => do
    let { values, isBool } ← stack.back?
    return stack.pop.push { values := mapValues (fun x => if isBool then 1 - x else (~~~x.toInt64).toFloat) values, isBool }
  | "pop" => some fun stack => if stack.isEmpty then none else some stack.pop
  | "dup" => some fun stack => return stack.push (← stack.back?)
  | "exch" => some fun stack => return stack.pop.pop.push (← stack.back?) |>.push (← stack.pop.back?)
  | "copy" => some fun stack => do
    let count := (← (← stack.back?).same?).toUInt64.toNat
    if stack.pop.size < count then none else return stack.pop ++ stack.pop.extract (stack.pop.size - count) stack.pop.size
  | "index" => some fun stack => do
    let index := (← (← stack.back?).same?).toUInt64.toNat
    if stack.pop.size ≤ index then none else return stack.pop.push (← stack.pop[stack.pop.size - 1 - index]?)
  | "roll" => some roll
  | _ => none

/-- Reads steps up to the closing brace. -/
def read (data : ByteArray) (position : Nat) (steps : Array Step) (blocks : Array (Array Step)) :
    (budget depth : Nat) → Option (Array Step × Nat)
  | 0, _ => none
  | _, 0 => none
  | budget + 1, depth + 1 => do
    let start := Syntax.skipSpace data position
    let byte := Syntax.byteAt data start
    if byte == '}'.toUInt8 then return (steps, start + 1)
    else if byte == '{'.toUInt8 then
      let (block, next) ← read data (start + 1) #[] #[] budget depth
      read data next steps (blocks.push block) budget (depth + 1)
    else if let some (value, next) := Syntax.number? data start then
      read data next (steps.push (.push (value.toFloat?.getD 0) false)) blocks budget (depth + 1)
    else
      let stop := Syntax.skipWhile Syntax.isRegular data start
      if stop == start then none
      else
        let step ← match Syntax.latin1 (data.extract start stop), blocks with
          | "true", _ => some (.push 1 true)
          | "false", _ => some (.push 0 true)
          | "if", #[whenTrue] => some (.branch whenTrue #[])
          | "ifelse", #[whenTrue, whenFalse] => some (.branch whenTrue whenFalse)
          | name, #[] => .apply <$> action? name
          | _, _ => none
        read data stop (steps.push step) #[] budget (depth + 1)

/-- For each point, the value of one column or another, going by whether the first holds 1. -/
def choose (holds first second : FloatArray) : FloatArray :=
  first.size.fold (init := first) fun index _ values =>
    if holds.get! index == 1 then values else values.set! index (second.get! index)

/-- Runs steps for `count` points together. Where these part ways, both ways are taken, and each point keeps its own. -/
partial def runSteps (steps : Array Step) (count : Nat) (stack : Array Column) : Option (Array Column) :=
  steps.foldlM (init := stack) fun stack step =>
    match step with
    | .push value isBool => some (stack.push { values := constant count value, isBool })
    | .apply action => (action stack).filter (·.size ≤ 1000)
    | .branch whenTrue whenFalse => do
      let { values := holds, isBool := true } ← stack.back? | none
      match ({ values := holds } : Column).same? with
      | some value => runSteps (if value == 1 then whenTrue else whenFalse) count stack.pop
      | none =>
        let first ← runSteps whenTrue count stack.pop
        let second ← runSteps whenFalse count stack.pop
        if first.size != second.size then none
        else (first.zip second).mapM fun (first, second) =>
          if first.isBool != second.isBool then none
          else some { first with values := choose holds first.values second.values }

partial def countSteps (steps : Array Step) : Nat :=
  steps.foldl (init := 0) fun sum step => sum + match step with
    | .branch whenTrue whenFalse => 1 + countSteps whenTrue + countSteps whenFalse
    | _ => 1

end Calculator

inductive Function where
  | sampled (domain range encode decode : Array Float) (sizes : Array Nat) (outputs : Nat)
      (samples : FloatArray)
  | exponential (domain range first last : Array Float) (exponent : Float)
  | stitching (domain range : Array Float) (parts : Array Function) (bounds encode : Array Float)
  | calculator (domain range : Array Float) (steps : Array Calculator.Step)
  /-- One function for each output. -/
  | parallel (parts : Array Function)
deriving Inhabited

namespace Function

/-- Reads big-endian samples of `bits` bits as fractions of the largest. -/
def readSamples (data : ByteArray) (bits count : Nat) : FloatArray :=
  let largest := (2 ^ bits - 1 : Nat).toFloat
  count.fold (init := .emptyWithCapacity count) fun index _ out =>
    let start := index * bits
    let value := bits.fold (init := 0) fun offset _ value =>
      let position := start + offset
      value * 2 + ((Syntax.byteAt data (position / 8)).toNat >>> (7 - position % 8)) % 2
    out.push (value.toFloat / largest)

def read (file : File) (object : Object) : (depth : Nat) → Option Function
  | 0 => none
  | depth + 1 =>
    match file.resolve object with
    | .array items => .parallel <$> items.mapM (read file · depth)
    | object => do
      let dict := object.toDict
      let domain := file.getFloats dict "Domain"
      let range := file.getFloats dict "Range"
      let orElse (values default : Array Float) := if values.isEmpty then default else values
      match (file.get dict "FunctionType").toNat? with
      | some 0 =>
        let sizes := (file.getItems dict "Size").map (·.toNat?.getD 1)
        let bits := (file.get dict "BitsPerSample").toNat?.getD 8
        let outputs := range.size / 2
        let count := sizes.foldl (· * ·) outputs
        let data := file.streamData object
        if count == 0 || bits == 0 || bits > 32 || count * bits > data.size * 8 + 7 then none
        else
          return .sampled domain range
            (orElse (file.getFloats dict "Encode") (sizes.flatMap fun size => #[0, (size - 1).toFloat]))
            (orElse (file.getFloats dict "Decode") range) sizes outputs (readSamples data bits count)
      | some 2 =>
        return .exponential domain range (orElse (file.getFloats dict "C0") #[0])
          (orElse (file.getFloats dict "C1") #[1]) ((file.get dict "N").toFloat?.getD 1)
      | some 3 =>
        let parts ← (file.getItems dict "Functions").mapM (read file · depth)
        if parts.isEmpty then none
        else return .stitching domain range parts (file.getFloats dict "Bounds") (file.getFloats dict "Encode")
      | some 4 =>
        let data := file.streamData object
        let start := Syntax.skipSpace data 0
        if Syntax.byteAt data start != '{'.toUInt8 then none
        else
          let (steps, _) ← Calculator.read data (start + 1) #[] #[] (data.size + 1) 64
          return .calculator domain range steps
      | _ => none

def clamp (limits values : Array Float) : Array Float :=
  values.mapIdx fun index value =>
    if h : 2 * index + 1 < limits.size then max limits[2 * index] (min limits[2 * index + 1] value) else value

def interpolate (x x₀ x₁ y₀ y₁ : Float) : Float :=
  if x₁ == x₀ then y₀ else y₀ + (x - x₀) * (y₁ - y₀) / (x₁ - x₀)

/-- The samples at a point of the grid, averaged between the corners of the cell it falls in. `place`
is the index of the corner chosen so far and `stride` the distance between neighbours along `axis`. -/
def blend (samples : FloatArray) (sizes : Array Nat) (inputs : Array Float) (output outputs : Nat) :
    (left : Nat) → (axis place stride : Nat) → Float
  | 0, _, place, _ => samples.get! (place * outputs + output)
  | left + 1, axis, place, stride =>
    let size := sizes.getD axis 1
    let input := max 0 (min (size - 1).toFloat (inputs.getD axis 0))
    let low := input.floor.toUInt64.toNat
    let part := input - input.floor
    let next := blend samples sizes inputs output outputs left (axis + 1) (place + low * stride) (stride * size)
    if part == 0 then next
    else
      next * (1 - part) + part * blend samples sizes inputs output outputs left (axis + 1)
        (place + (low + 1) * stride) (stride * size)

/-- Runs a calculator for many points together, unless they part ways too much for that. Each array holds the same input of
every point, or the same output. -/
def calculate? (domain range : Array Float) (steps : Array Calculator.Step) (inputs : Array FloatArray) :
    Option (Array FloatArray) := do
  let limit (limits : Array Float) (columns : Array FloatArray) : Array FloatArray := columns.mapIdx fun index values =>
    if h : 2 * index + 1 < limits.size then
      let low := limits[2 * index]
      let high := limits[2 * index + 1]
      Calculator.mapValues (fun value => max low (min high value)) values
    else values
  let count := (inputs.getD 0 .empty).size
  let stack ← Calculator.runSteps steps count ((limit domain inputs).map fun values => { values })
  return limit range ((stack.extract (stack.size - range.size / 2) stack.size).map (·.values))

partial def eval (function : Function) (inputs : Array Float) : Array Float :=
  match function with
  | .sampled domain range encode decode sizes outputs samples =>
    let inputs := (clamp domain inputs).mapIdx fun axis x =>
      interpolate x (domain.getD (2 * axis) 0) (domain.getD (2 * axis + 1) 1)
        (encode.getD (2 * axis) 0) (encode.getD (2 * axis + 1) 1)
    clamp range <| .ofFn (n := outputs) fun output =>
      interpolate (blend samples sizes inputs output outputs sizes.size 0 0 1) 0 1
        (decode.getD (2 * output) 0) (decode.getD (2 * output + 1) 1)
  | .exponential domain range first last exponent =>
    let x := (clamp domain inputs).getD 0 0
    let power := if exponent == 1 then x else x.pow exponent
    clamp range (first.mapIdx fun index low => low + power * (last.getD index 0 - low))
  | .stitching domain range parts bounds encode =>
    let x := (clamp domain inputs).getD 0 0
    let index := min (bounds.countP (· ≤ x)) (parts.size - 1)
    let low := if index == 0 then domain.getD 0 0 else bounds.getD (index - 1) 0
    let high := if index < bounds.size then bounds.getD index 1 else domain.getD 1 1
    let x := interpolate x low high (encode.getD (2 * index) 0) (encode.getD (2 * index + 1) 1)
    clamp range ((parts.getD index default).eval #[x])
  | .calculator domain range steps =>
    match calculate? domain range steps (inputs.map fun x => ⟨#[x]⟩) with
    | some outputs => outputs.map (·.get! 0)
    | none => .replicate (range.size / 2) 0
  | .parallel parts => parts.flatMap (·.eval inputs)

/-- The outputs of a function at many points. Each array holds the same input of every point, or the same output. -/
partial def evalMany (function : Function) (inputs : Array FloatArray) : Array FloatArray :=
  let oneByOne (_ : Unit) : Array FloatArray :=
    let points := Array.ofFn (n := (inputs.getD 0 .empty).size) fun point => function.eval (inputs.map (·.get! point))
    (Array.range (points.getD 0 #[]).size).map fun output => ⟨points.map (·.getD output 0)⟩
  match function with
  | .calculator domain range steps => (calculate? domain range steps inputs).getD (oneByOne ())
  | .parallel parts => parts.flatMap (·.evalMany inputs)
  | _ => oneByOne ()

/-- About how much work a point takes. -/
partial def cost : Function → Nat
  | .sampled _ _ _ _ sizes outputs _ => outputs * 2 ^ sizes.size
  | .exponential _ _ first .. => first.size
  | .stitching _ _ parts .. => (parts.map cost).foldl max 1
  | .calculator _ _ steps => Calculator.countSteps steps
  | .parallel parts => (parts.map cost).foldl (· + ·) 1

/-- Where a function of one number may bend or jump. -/
partial def bends (function : Function) : Array Float :=
  match function with
  | .sampled domain _ encode _ sizes _ _ =>
    domain ++ (Array.range (sizes.getD 0 0)).map fun sample =>
      interpolate sample.toFloat (encode.getD 0 0) (encode.getD 1 1) (domain.getD 0 0) (domain.getD 1 1)
  | .exponential domain .. => domain
  | .stitching domain _ parts bounds encode =>
    let ends := (domain.extract 0 1 ++ bounds).push (domain.getD 1 1)
    ends ++ (Array.range parts.size).flatMap fun index => parts[index]!.bends.map fun x =>
      interpolate x (encode.getD (2 * index) 0) (encode.getD (2 * index + 1) 1) (ends.getD index 0) (ends.getD (index + 1) 1)
  | .calculator domain .. => (Array.range 17).map fun index => interpolate index.toFloat 0 16 (domain.getD 0 0) (domain.getD 1 1)
  | .parallel parts => parts.flatMap bends

end Function

end Pdf
