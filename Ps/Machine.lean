import Ps.Canvas
import Ps.CodeMap
import Ps.PrinterFonts
import Ps.Resources

/-! The machine that runs a PostScript program: its stacks, its memory, and what it may use of time and space.

The compiler takes a structure apart and puts it together again for every change, so the parts that change most often lie in
small structures, and the changes that every step makes are functions that are not inlined. -/

namespace Ps

/-- What ends a procedure before its last step. -/
inductive Signal where
  /-- An operator found something wrong. The interpreter turns this into a `stop` once the program has had its say. -/
  | error (name : String)
  | stop
  | exit
  /-- The program is over. -/
  | quit
  /-- It cannot go on, whatever the program thinks of it. -/
  | refuse (reason : String)
  /-- It cannot go on before somebody has looked for something outside. -/
  | wants (need : Need)
deriving Inhabited

/-- Where the bytes of a file come from beyond those that it has at hand. -/
inductive Source where
  | none
  /-- The encrypted part of a font: the file it is in, where it starts there, the cipher's state after what is at hand, and
  whether it is written in hexadecimal. -/
  | cipher (under start : Nat) (key : UInt16) (isHexadecimal : Bool)
  /-- A filter, by its name in PDF, its parameters, and what it reads from. -/
  | filter (name : String) (parameters : Option Nat) (under : Value)
deriving Inhabited

structure File where
  data : ByteArray := .empty
  position : Nat := 0
  source : Source := .none
  isOpen : Bool := true
deriving Inhabited

inductive SavedKind where
  | gsave
  | save (id : Nat)
  /-- The start of a glyph or a pattern, beyond which its program may not restore anything. -/
  | wall
deriving BEq, Inhabited

/-- The memory as it was at a `save`. Strings keep changes. -/
structure Snapshot where
  id : Nat
  arrays : Array (Array Value)
  dicts : Array Dict
  strings : Nat
  files : Nat
  used : Nat
  isGlobal : Bool
deriving Inhabited

/-- What lies in global memory, which a `restore` leaves alone: the numbers of the blocks, the lowest first, and about how
many bytes they take. -/
structure Global where
  arrays : Array Nat := #[]
  strings : Array Nat := #[]
  dicts : Array Nat := #[]
  used : Nat := 0
deriving Inhabited

structure Memory where
  arrays : Array (Array Value) := #[#[]]
  strings : Array ByteArray := #[.empty]
  dicts : Array Dict := #[]
  /-- The dictionaries on the dictionary stack, the innermost last. -/
  scopes : Array Nat := #[]
  names : Names := {}
  /-- Where each name is a key: 0 stands for nowhere, a number for the dictionary before that one, and `several` for more
  than one. Most names are in one alone, which saves looking through the stack. -/
  homes : Array Nat := #[]
  /-- About how many bytes all that takes, how many the open files hold, and how many it may be. -/
  used : Nat := 0
  buffered : Nat := 0
  most : Nat := 2 ^ 29
  snapshots : List Snapshot := []
  global : Global := {}
  /-- Whether new things go there. -/
  isGlobal : Bool := false
deriving Inhabited

/-- What a program said of a glyph that it draws: how far it moves the pen, the box around it, and whether it is only a
shape, which gets its colour from the text that it is in. -/
structure Cell where
  width : Float
  height : Float
  box : Pdf.Rectangle := { left := 0, low := 0, right := 0, high := 0 }
  /-- What it said for text that runs down. -/
  down : Option DownMetrics := none
  /-- The same box where the glyph is drawn. -/
  area : Pdf.Path := #[]
  isShape : Bool := false
deriving Inhabited

/-- What a program tells the PDF with `pdfmark`, such as a link. -/
structure Note where
  /-- What kind of thing it is, such as `ANN`. -/
  kind : String
  /-- The part of the PDF that it is about, if that has a name: `Catalog` for `{Catalog}`. -/
  subject? : Option String := none
  /-- What it says, without what refers to other parts by their names. Areas are in points, from the lower left corner of the page. -/
  entries : Pdf.Dict

/-- What has been painted, and how the next thing will be. -/
structure Page where
  graphics : Graphics := {}
  saved : List (SavedKind × Graphics) := []
  /-- How many of those there are, and how many steps their paths have. -/
  savedCount : Nat := 0
  savedSteps : Nat := 0
  /-- The part of the page that shows, and the matrix that a program begins with. -/
  area : Pdf.Rectangle := { left := 0, low := 0, right := 612, high := 792 }
  base : Pdf.Matrix := {}
  /-- The graphics states that a program keeps as values. -/
  kept : Array Graphics := #[]
  canvas : Canvas := {}
  /-- The pictures that the program has begun to keep, the innermost first, each with the canvas to go back to. -/
  unfinished : List (Canvas × Name × Form) := []
  resources : Resources := {}
  /-- The glyph that is being drawn, once the program has said how large it is. -/
  cell : Option Cell := none
  notes : Array Note := #[]
  /-- Whether this is a page of a document, which goes on up to the end of its program. A picture only goes on up to a `showpage`. -/
  isInDocument : Bool := false
deriving Inhabited

/-- What the page itself shows, without the pictures that are being made for later. -/
def Page.outermost (page : Page) : Canvas := (page.unfinished.getLast?.map (·.1)).getD page.canvas

/-- What the machine keeps besides, and seldom changes. -/
structure Surroundings where
  supplies : Supplies := {}
  /-- The last number given to something that has to differ from all others. -/
  serial : Nat := 0
  /-- What the program printed. -/
  said : ByteArray := .empty
  /-- The last error that nothing but `stopped` dealt with, and what it was found in. -/
  complaint : Option (String × String) := none
  /-- The state of the random number generator. -/
  random : UInt32 := 1
  isPacking : Bool := false
  /-- The character maps that the program has made, which it knows by their places here. -/
  codeMaps : Array CodeMap := #[]
  /-- The one that it is making, and the font that the codes lead to which it adds. -/
  codeMap : CodeMap := {}
  codeFont : Nat := 0
deriving Inhabited

structure Machine where
  /-- The operand stack. Values above `depth` have been popped, and come back if the operator that took them fails. -/
  stack : Array Value := #[]
  depth : Nat := 0
  /-- How many more steps the program may take. -/
  work : Nat := 0
  memory : Memory := {}
  page : Page := {}
  files : Array File := #[]
  /-- The files that are being run, the innermost last. -/
  running : Array Nat := #[]
  around : Surroundings := {}
deriving Inhabited

abbrev M := EStateM Signal Machine

/-- How many units of the page make up a point. Programs that round to whole pixels find as fine a page as they would with
Ghostscript, which most of these files have been made to work with. -/
def pageUnit : Float := 10

def several : Nat := 2 ^ 40

/-- Notes that a dictionary has a key. What is noted stays when the key goes. -/
def Memory.noteKey (m : Memory) (block key : Nat) : Memory :=
  if key % 8 != 0 then m
  else
    let { homes, names, .. } := m
    let homes := if homes.size < names.texts.size then homes ++ Array.replicate (names.texts.size - homes.size) 0 else homes
    { m with homes := homes.modify (key / 8) fun home => if home == 0 || home == block + 1 then block + 1 else several }

namespace Machine

/-- The blocks of the dictionaries that every program finds. -/
def systemDict : Nat := 0
def globalDict : Nat := 1
def userDict : Nat := 2
def errorDict : Nat := 3
def dollarError : Nat := 4

/-- How much of what a program prints is kept. -/
def mostSaid : Nat := 2 ^ 20
def mostOperands : Nat := 100000
def mostScopes : Nat := 1000
/-- How deeply procedures may be nested. -/
def mostLevels : Nat := 800
def mostSaved : Nat := 100000
/-- How many steps all paths together may have. -/
def mostPathSteps : Nat := 2 ^ 24

@[noinline] def tick (s : Machine) (steps : Nat) : Machine := { s with work := s.work - steps }

@[noinline] def put (s : Machine) (value : Value) : Machine :=
  if s.depth < s.stack.size then { s with stack := s.stack.set! s.depth value, depth := s.depth + 1 }
  else { s with stack := s.stack.push value, depth := s.depth + 1 }

@[noinline] def withDepth (s : Machine) (depth : Nat) : Machine := { s with depth }

/-- Puts one value in the place of the last `count`. -/
@[noinline] def exchange (s : Machine) (count : Nat) (value : Value) : Machine :=
  { s with stack := s.stack.set! (s.depth - count) value, depth := s.depth - count + 1 }

/-- The value that is so many places below the top. -/
@[inline] def operand (s : Machine) (place : Nat) : Value := s.stack.getD (s.depth - 1 - place) .null

@[noinline] def withMemory (s : Machine) (change : Memory → Memory) : Machine :=
  let { stack, depth, work, memory, page, files, running, around } := s
  { stack, depth, work, memory := change memory, page, files, running, around }

@[noinline] def withPage (s : Machine) (change : Page → Page) : Machine :=
  let { stack, depth, work, memory, page, files, running, around } := s
  { stack, depth, work, memory, page := change page, files, running, around }

@[noinline] def withAround (s : Machine) (change : Surroundings → Surroundings) : Machine :=
  { s with around := change s.around }

@[inline] def dict (s : Machine) (block : Nat) : Dict := s.memory.dicts.getD block {}

/-- The value of a name in the innermost dictionary that has it. -/
def lookup? (s : Machine) (name : Name) : Option Value :=
  let { dicts, scopes, homes, .. } := s.memory
  let home := homes.getD name 0
  if home == several then go dicts scopes (name * 8) scopes.size
  else if home != 0 && scopes.contains (home - 1) then (dicts.getD (home - 1) {}).entries[name * 8]?
  else none
where
  go (dicts : Array Dict) (scopes : Array Nat) (key : Nat) : Nat → Option Value
    | 0 => none
    | place + 1 =>
      match (dicts.getD (scopes.getD place 0) {}).entries[key]? with
      | some value => some value
      | none => go dicts scopes key place

end Machine

@[inline] def fail {α : Type} (name : String) : M α := throw (.error name)

def takesTooLong : String := "the program takes too long"
def needsTooMuch : String := "the program needs too much memory"

/-- Takes something from what a program may use, so that nothing runs forever. -/
@[inline] def spend (steps : Nat) : M Unit := fun s =>
  if s.work ≥ steps then .ok () (s.tick steps) else .error (.refuse takesTooLong) (s.tick s.work)

/-- Counts bytes that the program is about to hold, in global memory or in the other. -/
def allocateIn (isGlobal : Bool) (bytes : Nat) : M Unit := fun s =>
  if s.memory.used + s.memory.buffered + s.memory.global.used + bytes ≤ s.memory.most then
    .ok () (s.withMemory fun m =>
      if isGlobal then { m with global := { m.global with used := m.global.used + bytes } } else { m with used := m.used + bytes })
  else .error (.refuse needsTooMuch) s

def allocate (bytes : Nat) : M Unit := do allocateIn (← get).memory.isGlobal bytes

/-- Counts bytes that a file is about to hold until it is closed. -/
def buffer (bytes : Nat) : M Unit := fun s =>
  if s.memory.used + s.memory.buffered + s.memory.global.used + bytes ≤ s.memory.most then
    .ok () (s.withMemory fun m => { m with buffered := m.buffered + bytes })
  else .error (.refuse needsTooMuch) s

def newSerial : M Nat := modifyGet fun s =>
  (s.around.serial + 1, s.withAround fun around => { around with serial := around.serial + 1 })

/-! ## The operand stack -/

@[inline] def push (value : Value) : M Unit := fun s =>
  if s.depth ≥ Machine.mostOperands then .error (.error "stackoverflow") s else .ok () (s.put value)

@[inline] def pushInt (value : Int) : M Unit := push (.ofInt value)
@[inline] def pushReal (value : Float) : M Unit := push (.ofFloat value)
@[inline] def pushBool (value : Bool) : M Unit := push (.bool value)

/-- The value that is so many places below the top. -/
@[inline] def peek (place : Nat := 0) : M Value := fun s =>
  if place < s.depth then .ok (s.operand place) s else .error (.error "stackunderflow") s

@[inline] def drop (count : Nat := 1) : M Unit := fun s =>
  if count ≤ s.depth then .ok () (s.withDepth (s.depth - count)) else .error (.error "stackunderflow") s

@[inline] def pop : M Value := fun s =>
  if s.depth == 0 then .error (.error "stackunderflow") s else .ok (s.operand 0) (s.withDepth (s.depth - 1))

/-- Puts one value in the place of the last `count`, which the caller has looked at. -/
@[inline] def replace (count : Nat) (value : Value) : M Unit := fun s => .ok () (s.exchange count value)

def popFloat : M Float := do
  match ← pop with
  | .real value => return value
  | .int value => return .ofInt value
  | _ => fail "typecheck"

def popInt : M Int := do
  let .int value ← pop | fail "typecheck"
  return value

/-- An integer that may not be negative. -/
def popNat : M Nat := do
  let value ← popInt
  if value < 0 then fail "rangecheck"
  return value.toNat

def popBool : M Bool := do
  let .bool value ← pop | fail "typecheck"
  return value

def popDict : M Nat := do
  let .dict block ← pop | fail "typecheck"
  return block

def popArray : M Span := do
  let .array span _ ← pop | fail "typecheck"
  return span

def popProcedure : M Value := do
  match ← pop with
  | .array span isExecutable => return .array span isExecutable
  | _ => fail "typecheck"

def popString : M Span := do
  let .string span _ ← pop | fail "typecheck"
  return span

/-! ## Memory -/

/-- The items of a stretch of an array. -/
def items (span : Span) : M (Array Value) := fun s =>
  let block := s.memory.arrays.getD span.block #[]
  if span.start == 0 && span.length == block.size then .ok block s
  else .ok (block.extract span.start (span.start + span.length)) s

def item (span : Span) (index : Nat) : M Value := fun s =>
  .ok ((s.memory.arrays.getD span.block #[]).getD (span.start + index) .null) s

@[inline] def updateArray (block : Nat) (change : Array Value → Array Value) : M Unit := fun s =>
  .ok () (s.withMemory fun m => { m with arrays := m.arrays.modify block change })

@[inline] def updateString (block : Nat) (change : ByteArray → ByteArray) : M Unit := fun s =>
  .ok () (s.withMemory fun m => { m with strings := m.strings.modify block change })

@[inline] def updateDict (block : Nat) (change : Dict → Dict) : M Unit := fun s =>
  .ok () (s.withMemory fun m => { m with dicts := m.dicts.modify block change })

def setItem (span : Span) (index : Nat) (value : Value) : M Unit :=
  updateArray span.block (·.setIfInBounds (span.start + index) value)

/-- Notes that a new block lies in global memory, if that is where new things go. -/
@[inline] def Memory.noteNew (m : Memory) (note : Global → Global) : Memory :=
  if m.isGlobal then { m with global := note m.global } else m

/-- Puts an array into memory. -/
def newArray (items : Array Value) (isExecutable : Bool := false) : M Value := do
  if items.isEmpty then return .array {} isExecutable
  allocate (32 + 24 * items.size)
  modifyGet fun s =>
    let block := s.memory.arrays.size
    (.array { block, start := 0, length := items.size } isExecutable,
      s.withMemory fun m => { m with arrays := m.arrays.push items }.noteNew fun g => { g with arrays := g.arrays.push block })

def bytesOf (span : Span) : M ByteArray := fun s =>
  let block := s.memory.strings.getD span.block .empty
  if span.start == 0 && span.length == block.size then .ok block s
  else .ok (block.extract span.start (span.start + span.length)) s

def byteOf (span : Span) (index : Nat) : M UInt8 := fun s =>
  .ok (Pdf.Syntax.byteAt (s.memory.strings.getD span.block .empty) (span.start + index)) s

/-- Writes bytes into a string from one of its places on. The caller makes sure that they fit. -/
def setBytes (span : Span) (index : Nat) (bytes : ByteArray) : M Unit :=
  updateString span.block fun block =>
    if span.start + index + bytes.size ≤ block.size then bytes.copySlice 0 block (span.start + index) bytes.size else block

def setByte (span : Span) (index : Nat) (byte : UInt8) : M Unit :=
  updateString span.block fun block =>
    if h : span.start + index < block.size then block.set (span.start + index) byte else block

def newString (bytes : ByteArray) (isExecutable : Bool := false) : M Value := do
  if bytes.size == 0 then return .string {} isExecutable
  allocate (48 + bytes.size)
  modifyGet fun s =>
    let block := s.memory.strings.size
    (.string { block, start := 0, length := bytes.size } isExecutable,
      s.withMemory fun m => { m with strings := m.strings.push bytes }.noteNew fun g => { g with strings := g.strings.push block })

def newDict (capacity : Nat := 0) (entries : Std.HashMap Nat Value := {}) : M Nat := do
  allocate (160 + 64 * entries.size)
  modifyGet fun s =>
    let block := s.memory.dicts.size
    (block, s.withMemory fun m =>
      let m := { m with dicts := m.dicts.push { entries, capacity } }.noteNew fun g => { g with dicts := g.dicts.push block }
      entries.fold (init := m) fun m key _ => m.noteKey block key)

/-! ## Names and dictionaries -/

def internBytes (data : ByteArray) (start stop : Nat) : M Name := modifyGet fun s =>
  let names := s.memory.names
  match names.find? data start stop with
  | some name => (name, s)
  | none => (names.texts.size, s.withMemory fun m => { m with names := m.names.add data start stop })

def intern (text : String) : M Name := do
  let bytes : ByteArray := text.foldl (init := .empty) fun out letter => out.push letter.toNat.toUInt8
  internBytes bytes 0 bytes.size

/-- The letters of a name, one character for each byte. -/
def textOf (name : Name) : M String := fun s => .ok (Pdf.Syntax.latin1 (s.memory.names.bytes name)) s

/-- The number under which dictionaries keep a value. -/
def keyOf (value : Value) : M Nat := do
  match value with
  | .name letters _ => return letters * 8
  | .string span _ =>
    let bytes ← bytesOf span
    return (← internBytes bytes 0 bytes.size) * 8
  | value =>
    let some key := value.toKey? | fail "typecheck"
    return key

@[inline] def find? (block key : Nat) : M (Option Value) := fun s => .ok ((s.dict block).entries[key]?) s

/-- The entry of a dictionary with a name that the interpreter knows. -/
def entry? (block : Nat) (name : String) : M (Option Value) := do find? block ((← intern name) * 8)

/-- Whether a list of global blocks has one. -/
def isAmong (blocks : Array Nat) (block : Nat) : Bool := blocks.binSearchContains block (· < ·)

def store (block key : Nat) (value : Value) : M Unit := do
  let s ← get
  if !(s.dict block).entries.contains key then
    allocateIn (isAmong s.memory.global.dicts block) 64
    modify (·.withMemory (·.noteKey block key))
  updateDict block fun dict => { dict with entries := dict.entries.insert key value }

def storeEntry (block : Nat) (name : String) (value : Value) : M Unit := do store block ((← intern name) * 8) value

/-- Looks a key up in all dictionaries on the stack, the innermost first, and tells which one has it. -/
def search? (key : Nat) : M (Option (Nat × Value)) := fun s =>
  .ok (go s s.memory.scopes.size) s
where
  go (s : Machine) : Nat → Option (Nat × Value)
    | 0 => none
    | place + 1 =>
      let block := s.memory.scopes.getD place 0
      match (s.dict block).entries[key]? with
      | some value => some (block, value)
      | none => go s place

/-- The dictionary that `def` writes to. -/
def innermost : M Nat := fun s => .ok (s.memory.scopes.back?.getD Machine.userDict) s

/-! ## The graphics state -/

@[inline] def graphics : M Graphics := fun s => .ok s.page.graphics s

@[inline] def updateGraphics (change : Graphics → Graphics) : M Unit := fun s =>
  .ok () (s.withPage fun page => { page with graphics := change page.graphics })

@[inline] def draw (change : Canvas → Canvas) : M Unit := fun s =>
  .ok () (s.withPage fun page => { page with canvas := change page.canvas })

/-- The six numbers of a matrix, as a program holds them. -/
def matrixOf (span : Span) : M Pdf.Matrix := do
  if span.length != 6 then fail "rangecheck"
  let some numbers := (← items span).mapM Value.toFloat? | fail "typecheck"
  let some matrix := Pdf.Matrix.ofFloats? numbers | fail "rangecheck"
  return matrix

def matrixValues (m : Pdf.Matrix) : Array Value := #[m.a, m.b, m.c, m.d, m.e, m.f].map .ofFloat

@[inline] def Value.isNumber : Value → Bool
  | .int _ | .real _ => true
  | _ => false

@[inline] def Value.asFloat : Value → Float
  | .int value => .ofInt value
  | .real value => value
  | _ => 0

/-- Takes the last two numbers from the stack. -/
@[inline] def withPair (use : Float → Float → M Unit) : M Unit := fun s =>
  if s.depth < 2 then .error (.error "stackunderflow") s
  else
    let x := s.operand 1
    let y := s.operand 0
    if x.isNumber && y.isNumber then use x.asFloat y.asFloat (s.withDepth (s.depth - 2)) else .error (.error "typecheck") s

/-- Takes the last `count` numbers from the stack, the lowest first. -/
def popFloats (count : Nat) : M (Array Float) := fun s =>
  if s.depth < count then .error (.error "stackunderflow") s
  else
    match (s.stack.extract (s.depth - count) s.depth).mapM Value.toFloat? with
    | some values => .ok values (s.withDepth (s.depth - count))
    | none => .error (.error "typecheck") s

/-- Writes a matrix into an array of six. -/
def setMatrix (span : Span) (m : Pdf.Matrix) : M Unit := do
  if span.length < 6 then fail "rangecheck"
  for value in matrixValues m, index in [0:6] do setItem span index value

end Ps
