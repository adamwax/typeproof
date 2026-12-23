import Ps.Operators.Basic

/-! Operators on arrays, strings, and dictionaries. -/

namespace Ps

/-- Runs a loop, which an `exit` in it ends. -/
@[inline] def untilExit (loop : M Unit) : M Unit := fun s =>
  let { running, .. } := s
  match loop s with
  | .error .exit s => .ok () { s with running }
  | outcome => outcome

/-- Part of a stretch, if it has that much. -/
def Span.part (span : Span) (start length : Nat) : M Span := do
  if start + length > span.length then fail "rangecheck"
  return { block := span.block, start := span.start + start, length }

def mostItems : Nat := 2 ^ 24

/-- An index into something of a certain length. -/
def indexOf (value : Value) (length : Nat) : M Nat := do
  let .int index := value | fail "typecheck"
  if index < 0 || index ≥ length then fail "rangecheck"
  return index.toNat

def getFrom (container key : Value) : M Value := do
  match container with
  | .array span _ => item span (← indexOf key span.length)
  | .string span _ => return .int (← byteOf span (← indexOf key span.length)).toNat
  | .dict block =>
    match ← find? block (← keyOf key) with
    | some value => return value
    | none => fail "undefined"
  | _ => fail "typecheck"

def putInto (container key value : Value) : M Unit := do
  match container with
  | .array span _ => setItem span (← indexOf key span.length) value
  | .string span _ =>
    let index ← indexOf key span.length
    let .int byte := value | fail "typecheck"
    if byte < 0 || byte > 255 then fail "rangecheck"
    setByte span index byte.toNat.toUInt8
  | .dict block => store block (← keyOf key) value
  | _ => fail "typecheck"

/-- Writes items into an array from one of its places on. The caller makes sure that they fit. -/
def setItems (span : Span) (index : Nat) (values : Array Value) : M Unit := do
  spend (values.size / 16)
  let write (block : Array Value) : Array Value := values.size.fold (init := block) fun offset _ block =>
    block.setIfInBounds (span.start + index + offset) (values.getD offset .null)
  updateArray span.block write

/-- Makes an array of everything above the last mark, which it takes away. -/
def collect (isExecutable : Bool) : M Unit := do
  let count ← countToMark
  let values ← top count
  let array ← newArray values isExecutable
  drop (count + 1)
  push array

/-- Makes a dictionary of the keys and values above the last mark. -/
def collectDict : M Unit := do
  let count ← countToMark
  if count % 2 == 1 then fail "rangecheck"
  let values ← top count
  let block ← newDict (count / 2)
  for index in [0:count / 2] do
    store block (← keyOf (values.getD (2 * index) .null)) (values.getD (2 * index + 1) .null)
  drop (count + 1)
  push (.dict block)

/-- Copies what is in one thing into another of its kind, and leaves the part of that which it takes up. -/
def copyValue : M Unit := do
  match ← peek with
  | .int count =>
    if count < 0 then fail "rangecheck"
    let count := count.toNat
    if (← get).depth < count + 1 then fail "stackunderflow"
    drop
    spend (count / 8)
    for value in ← top count do push value
  | .array target _ =>
    let .array source isExecutable ← peek 1 | fail "typecheck"
    let part ← target.part 0 source.length
    setItems part 0 (← items source)
    replace 2 (.array part isExecutable)
  | .string target _ =>
    let .string source isExecutable ← peek 1 | fail "typecheck"
    let part ← target.part 0 source.length
    setBytes part 0 (← bytesOf source)
    replace 2 (.string part isExecutable)
  | .dict target =>
    let .dict source ← peek 1 | fail "typecheck"
    let { entries, .. } := (← get).dict source
    spend entries.size
    for (key, value) in entries do store target key value
    replace 2 (.dict target)
  | .graphics target =>
    let .graphics source ← peek 1 | fail "typecheck"
    modify fun s => s.withPage fun page => { page with kept := page.kept.setIfInBounds target (page.kept.getD source {}) }
    replace 2 (.graphics target)
  | _ => fail "typecheck"

def forAll (run : Run) : M Unit := do
  let procedure ← popProcedure
  match ← pop with
  | .array span _ =>
    let values ← items span
    untilExit do for value in values do
      push value
      run procedure
  | .string span _ =>
    let bytes ← bytesOf span
    untilExit do for byte in bytes do
      push (.int byte.toNat)
      run procedure
  | .dict block =>
    let { entries, .. } := (← get).dict block
    untilExit do for (key, value) in entries do
      push (.ofKey key)
      push value
      run procedure
  | _ => fail "typecheck"

/-- Finds one string in another. -/
def find (text part : ByteArray) (isAnchored : Bool) : Option Nat :=
  if part.size > text.size then none
  else if isAnchored then if isAt 0 then some 0 else none
  else go 0 (text.size - part.size + 1)
where
  isAt (start : Nat) : Bool := part.size.all fun index _ => Pdf.Syntax.byteAt text (start + index) == Pdf.Syntax.byteAt part index
  go (start : Nat) : Nat → Option Nat
    | 0 => none
    | left + 1 => if isAt start then some start else go (start + 1) left

def searchString (isAnchored : Bool) : M Unit := do
  let part ← popString
  let text ← popString
  spend (text.length * (part.length / 16 + 1) / 16)
  match find (← bytesOf text) (← bytesOf part) isAnchored with
  | none =>
    push (.string text false)
    pushBool false
  | some start =>
    let stop := start + part.length
    push (.string (← text.part stop (text.length - stop)) false)
    push (.string (← text.part start part.length) false)
    if !isAnchored then push (.string (← text.part 0 start) false)
    pushBool true

def updateScopes (change : Array Nat → Array Nat) : M Unit :=
  modify fun s => s.withMemory fun m => { m with scopes := change m.scopes }

def beginDict (block : Nat) : M Unit := do
  if (← get).memory.scopes.size ≥ Machine.mostScopes then fail "dictstackoverflow"
  updateScopes (·.push block)

/-- How many dictionaries stay on the stack for good. -/
def permanentScopes : Nat := 3

def endDict : M Unit := do
  if (← get).memory.scopes.size ≤ permanentScopes then fail "dictstackunderflow"
  updateScopes (·.pop)

def composite : Array Operator := #[
  plain "array" do
    let count ← popNat
    if count > mostItems then fail "limitcheck"
    push (← newArray (.replicate count .null)),
  plain "[" (push .mark),
  plain "]" (collect false),
  plain "packedarray" do
    let count ← popNat
    let array ← newArray (← top count)
    drop count
    push array,
  plain "setpacking" do
    let isPacking ← popBool
    modify fun s => s.withAround fun around => { around with isPacking },
  plain "currentpacking" do pushBool (← get).around.isPacking,
  plain "string" do
    let count ← popNat
    if count > mostItems then fail "limitcheck"
    push (← newString (Pdf.zeros count)),
  plain "dict" do
    let count ← popNat
    push (.dict (← newDict count)),
  plain "<<" (push .mark),
  plain ">>" collectDict,
  plain "length" do
    match ← pop with
    | .array span _ | .string span _ => pushInt span.length
    | .dict block => pushInt ((← get).dict block).entries.size
    | .name name _ => pushInt ((← get).memory.names.bytes name).size
    | _ => fail "typecheck",
  plain "maxlength" do
    let { entries, capacity } := (← get).dict (← popDict)
    pushInt (max capacity entries.size),
  plain "get" do
    let key ← pop
    push (← getFrom (← pop) key),
  plain "put" do
    let value ← pop
    let key ← pop
    putInto (← pop) key value,
  plain "getinterval" do
    let count ← popNat
    let start ← popNat
    match ← pop with
    | .array span isExecutable => push (.array (← span.part start count) isExecutable)
    | .string span isExecutable => push (.string (← span.part start count) isExecutable)
    | _ => fail "typecheck",
  plain "putinterval" do
    let source ← pop
    let start ← popNat
    match ← pop, source with
    | .array span _, .array source _ => setItems (← span.part start source.length) 0 (← items source)
    | .string span _, .string source _ => setBytes (← span.part start source.length) 0 (← bytesOf source)
    | _, _ => fail "typecheck",
  plain "aload" do
    let .array span isExecutable ← pop | fail "typecheck"
    for value in ← items span do push value
    push (.array span isExecutable),
  plain "astore" do
    let .array span isExecutable ← pop | fail "typecheck"
    setItems span 0 (← top span.length)
    drop span.length
    push (.array span isExecutable),
  plain "copy" copyValue,
  calling "forall" forAll,
  plain "search" (searchString false),
  plain "anchorsearch" (searchString true),
  plain "concatstrings" do
    let last ← bytesOf (← popString)
    let first ← bytesOf (← popString)
    push (← newString (first ++ last)),
  plain "def" do
    let value ← pop
    let key ← keyOf (← pop)
    store (← innermost) key value,
  plain "load" do
    match ← search? (← keyOf (← pop)) with
    | some (_, value) => push value
    | none => fail "undefined",
  plain "store" do
    let value ← pop
    let key ← keyOf (← pop)
    match ← search? key with
    | some (block, _) => store block key value
    | none => store (← innermost) key value,
  plain "known" do
    let key ← keyOf (← pop)
    pushBool (← find? (← popDict) key).isSome,
  plain "where" do
    match ← search? (← keyOf (← pop)) with
    | some (block, _) =>
      push (.dict block)
      pushBool true
    | none => pushBool false,
  plain "undef" do
    let key ← keyOf (← pop)
    let block ← popDict
    updateDict block fun dict => { dict with entries := dict.entries.erase key },
  plain "begin" do beginDict (← popDict),
  plain "end" endDict,
  plain "currentdict" do push (.dict (← innermost)),
  plain "countdictstack" do pushInt (← get).memory.scopes.size,
  plain "dictstack" do
    let span ← popArray
    let scopes := (← get).memory.scopes.map Value.dict
    let part ← span.part 0 scopes.size
    setItems part 0 scopes
    push (.array part false),
  plain "cleardictstack" (updateScopes (·.extract 0 permanentScopes))]

end Ps
