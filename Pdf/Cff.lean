import Pdf.Bytes
import Pdf.Encoding
import Pdf.Outline

/-! Outlines from Adobe's Compact Font Format, which PDF calls `Type1C`, `CIDFontType0C`, and
`OpenType`. -/

namespace Pdf

open Syntax (byteAt)

/-- Stretches of a font file, each from its first byte to the one after its last. -/
abbrev Spans := Array (Nat × Nat)

structure Cff where
  data : ByteArray
  charStrings : Spans
  globalRoutines : Spans
  /-- One list of subroutines for each font dictionary; a font without CIDs has one. -/
  localRoutines : Array Spans
  /-- Which font dictionary each glyph uses, when there are several. -/
  selection : Array Nat
  /-- The outline space of each font dictionary. -/
  matrices : Array Matrix
  /-- The name of each glyph, or nothing in a font with CIDs. -/
  names : Array String
  /-- The CID of each glyph, or nothing in a font without them. -/
  cids : Array Nat
  /-- The glyph each code selects when the PDF does not say. -/
  encoding : Array Nat
deriving Inhabited

namespace Cff

/-- Reads an INDEX, returning its spans and the position after it. -/
def index (data : ByteArray) (position : Nat) : Spans × Nat :=
  let count := word16 data position
  if count == 0 then (#[], position + 2)
  else
    let size := (byteAt data (position + 2)).toNat
    let offset (i : Nat) : Nat :=
      size.fold (init := 0) fun byte _ value =>
        value * 256 + (byteAt data (position + 3 + i * size + byte)).toNat
    let base := position + 2 + (count + 1) * size
    let place (i : Nat) : Nat := min data.size (base + offset i)
    (.ofFn (n := count) fun i => (place i, place (i + 1)), place count)

/-- Reads a real number, coded as decimal digits in half bytes. -/
def real (data : ByteArray) (position : Nat) : (budget : Nat) → (text : String) → Float × Nat
  | 0, _ => (0, position)
  | budget + 1, text =>
    let byte := byteAt data position
    let digit (nibble : UInt8) : String :=
      if nibble < 10 then toString nibble.toNat
      else match nibble with
        | 10 => "."
        | 11 => "e"
        | 12 => "e-"
        | 14 => "-"
        | _ => ""
    let text := text ++ digit (byte >>> 4) ++ (if byte >>> 4 == 15 then "" else digit (byte &&& 15))
    if byte >>> 4 == 15 || byte &&& 15 == 15 then (parse text, position + 1)
    else real data (position + 1) budget text
where
  parse (text : String) : Float :=
    let (mantissa, exponent) := match text.splitOn "e" with
      | [mantissa, exponent] => (mantissa, exponent.toInt?.getD 0)
      | _ => (text, 0)
    let value := ((Syntax.number? mantissa.toUTF8 0).bind (·.1.toFloat?)).getD 0
    value * (10 : Float).pow (.ofInt exponent)

/-- Reads a DICT as its operators and their operands. Two-byte operators are numbered from 1200. -/
partial def dict (data : ByteArray) (position stop : Nat) (operands : Array Float := #[])
    (found : Array (Nat × Array Float) := #[]) : Array (Nat × Array Float) :=
  if position ≥ stop then found
  else
    let byte := (byteAt data position).toNat
    let push (value : Float) (next : Nat) := dict data next stop (operands.push value) found
    if byte == 12 then
      dict data (position + 2) stop #[] (found.push (1200 + (byteAt data (position + 1)).toNat, operands))
    else if byte < 22 then dict data (position + 1) stop #[] (found.push (byte, operands))
    else if byte == 28 then push (.ofInt (signed16 data (position + 1))) (position + 3)
    else if byte == 29 then
      let value := word32 data (position + 1)
      push (.ofInt (if value < 2147483648 then value else (value : Int) - 4294967296)) (position + 5)
    else if byte == 30 then
      let (value, next) := real data (position + 1) 64 ""
      push value next
    else if byte < 32 then dict data (position + 1) stop operands found
    else if byte < 247 then push (.ofInt ((byte : Int) - 139)) (position + 1)
    else if byte < 251 then
      push (.ofNat ((byte - 247) * 256 + (byteAt data (position + 1)).toNat + 108)) (position + 2)
    else if byte < 255 then
      push (.ofInt (-((byte - 251) * 256 + (byteAt data (position + 1)).toNat + 108 : Int))) (position + 2)
    else dict data (position + 1) stop operands found

def find? (entries : Array (Nat × Array Float)) (operator : Nat) : Option (Array Float) :=
  (entries.find? (·.1 == operator)).map (·.2)

def offset? (entries : Array (Nat × Array Float)) (operator : Nat) : Option Nat :=
  ((find? entries operator).bind (·.back?)).map (·.toUInt64.toNat)

/-- The string identifier, or CID, of each glyph. -/
def charset (data : ByteArray) (position count : Nat) : Array Nat := Id.run do
  let mut found := #[0]
  let mut next := position + 1
  match byteAt data position with
  | 0 =>
    for glyph in [1:count] do found := found.push (word16 data (next + 2 * (glyph - 1)))
  | format =>
    let wide := format != 1
    while found.size < count && next < data.size do
      let first := word16 data next
      let left := if wide then word16 data (next + 2) else (byteAt data (next + 2)).toNat
      for step in [0:min (left + 1) (count - found.size)] do found := found.push (first + step)
      next := next + (if wide then 4 else 3)
  return found

/-- The font dictionary of each glyph. -/
def fontSelection (data : ByteArray) (position count : Nat) : Array Nat := Id.run do
  if byteAt data position == 0 then
    return .ofFn (n := count) fun glyph => (byteAt data (position + 1 + glyph)).toNat
  let mut found := #[]
  for range in [0:word16 data (position + 1)] do
    let start := position + 3 + 3 * range
    let stop := min count (word16 data (start + 3))
    let chosen := (byteAt data (start + 2)).toNat
    for _ in [found.size:stop] do found := found.push chosen
  return found

/-- The glyph for each code, from the font's own encoding. -/
def ownEncoding (data : ByteArray) (position : Nat) (identifiers : Array Nat) : Array Nat := Id.run do
  let mut found := Array.replicate 256 0
  let format := byteAt data position
  let count := (byteAt data (position + 1)).toNat
  let mut next := position + 2
  let mut glyph := 1
  if format &&& 127 == 0 then
    for _ in [0:count] do
      found := found.set! (byteAt data next).toNat glyph
      next := next + 1
      glyph := glyph + 1
  else
    for _ in [0:count] do
      for step in [0:(byteAt data (next + 1)).toNat + 1] do
        found := found.set! (((byteAt data next).toNat + step) % 256) glyph
        glyph := glyph + 1
      next := next + 2
  if format ≥ 128 then
    for supplement in [0:(byteAt data next).toNat] do
      let start := next + 1 + 3 * supplement
      if let some extra := identifiers.findIdx? (· == word16 data (start + 1)) then
        found := found.set! (byteAt data start).toNat extra
  return found

/-- The number of each glyph by its name. -/
def glyphNumbers (names : Array String) : Std.HashMap String Nat :=
  names.size.fold (init := {}) fun glyph _ known => known.insertIfNew names[glyph] glyph

/-- The glyph for each code of an encoding that gives names. -/
def glyphsByName (names : Array String) (encoding : Encoding) : Array Nat :=
  let known := glyphNumbers names
  encoding.map fun name => known.getD name 0

def ofBytes (data : ByteArray) : Except String Cff := do
  if byteAt data 0 != 1 then throw "not a compact font"
  let (_, next) := index data (byteAt data 2).toNat
  let (dictionaries, next) := index data next
  let (strings, next) := index data next
  let (globalRoutines, _) := index data next
  let some (start, stop) := dictionaries[0]? | throw "a compact font without a dictionary"
  let top := dict data start stop
  let some position := offset? top 17 | throw "a compact font without glyphs"
  let (charStrings, _) := index data position
  let count := charStrings.size
  let routines (entries : Array (Nat × Array Float)) : Spans :=
    match find? entries 18 with
    | some #[size, start] =>
      let start := start.toUInt64.toNat
      match offset? (dict data start (min data.size (start + size.toUInt64.toNat))) 19 with
      | some offset => (index data (start + offset)).1
      | none => #[]
    | _ => #[]
  let matrix (entries : Array (Nat × Array Float)) : Option Matrix :=
    (find? entries 1207).bind Matrix.ofFloats?
  let thousandth := Matrix.scale 0.001 0.001
  if (find? top 1230).isSome then
    let fonts := match offset? top 1236 with
      | some position => (index data position).1.map fun (start, stop) => dict data start stop
      | none => #[]
    let matrices := fonts.map fun font =>
      match matrix font, matrix top with
      | some own, some shared => own * shared
      | some own, none => own
      | none, some shared => shared
      | none, none => thousandth
    return {
      data, charStrings, globalRoutines, matrices
      localRoutines := fonts.map routines
      selection := (offset? top 1237).elim #[] (fontSelection data · count)
      names := #[]
      cids := match offset? top 15 with
        | some position => if position > 2 then charset data position count else .range count
        | none => .range count
      encoding := #[] }
  else
    let identifiers := match offset? top 15 with
      | some position => if position > 2 then charset data position count else .range count
      | none => .range count
    let names := identifiers.map fun identifier =>
      if h : identifier < standardStrings.size then standardStrings[identifier]
      else match strings[identifier - standardStrings.size]? with
        | some (start, stop) => Syntax.latin1 (data.extract start (min stop (start + 127)))
        | none => ""
    let encoding := match offset? top 16 with
      | some position =>
        if position > 1 then ownEncoding data position identifiers else glyphsByName names .standard
      | none => glyphsByName names .standard
    return {
      data, charStrings, globalRoutines, names, encoding
      localRoutines := #[routines top]
      selection := #[]
      matrices := #[(matrix top).getD thousandth]
      cids := #[] }

/-- What running a glyph's program has done so far. -/
structure Machine where
  pen : OutlinePen := {}
  stack : Array Float := #[]
  stems : Nat := 0
  /-- Set once the optional width before the first operator has been passed. -/
  begun : Bool := false
  storage : Array Float := #[]
  finished : Bool := false
  budget : Nat := 100000

namespace Machine

def clear (m : Machine) : Machine := { m with stack := #[], begun := true }

/-- Drops the width that may come before the arguments of the first operator. -/
def takeWidth (m : Machine) (hasWidth : Bool) : Machine :=
  if !m.begun && hasWidth then { m with stack := m.stack.extract 1 m.stack.size, begun := true }
  else { m with begun := true }

def countStems (m : Machine) : Machine :=
  let m := m.takeWidth (m.stack.size % 2 == 1)
  { m with stems := m.stems + m.stack.size / 2, stack := #[] }

@[inline] def at_ (m : Machine) (index : Nat) : Float := m.stack.getD index 0

/-- Lines along one axis and then the other. -/
def alternatingLines (m : Machine) (horizontal : Bool) : Machine :=
  let (pen, _) := m.stack.foldl (init := (m.pen, horizontal)) fun (pen, horizontal) step =>
    (if horizontal then pen.line step 0 else pen.line 0 step, !horizontal)
  { m with pen }.clear

def lines (m : Machine) (start stop : Nat) : Machine :=
  { m with pen := ((stop - start) / 2).fold (init := m.pen) fun i _ pen =>
      pen.line (m.at_ (start + 2 * i)) (m.at_ (start + 2 * i + 1)) }

def curves (m : Machine) (start stop : Nat) : Machine :=
  { m with pen := ((stop - start) / 6).fold (init := m.pen) fun i _ pen =>
      let k := start + 6 * i
      pen.curve (m.at_ k) (m.at_ (k + 1)) (m.at_ (k + 2)) (m.at_ (k + 3)) (m.at_ (k + 4)) (m.at_ (k + 5)) }

/-- Curves that leave along one axis and arrive along the other, taking turns. -/
def turningCurves (m : Machine) (horizontal : Bool) : Machine :=
  let count := m.stack.size / 4
  let (pen, _) := count.fold (init := (m.pen, horizontal)) fun i _ (pen, horizontal) =>
    let k := 4 * i
    let last := if i + 1 == count && m.stack.size % 4 == 1 then m.at_ (k + 4) else 0
    (if horizontal then pen.curve (m.at_ k) 0 (m.at_ (k + 1)) (m.at_ (k + 2)) last (m.at_ (k + 3))
      else pen.curve 0 (m.at_ k) (m.at_ (k + 1)) (m.at_ (k + 2)) (m.at_ (k + 3)) last, !horizontal)
  { m with pen }.clear

/-- Curves that leave and arrive along the same axis. -/
def levelCurves (m : Machine) (horizontal : Bool) : Machine :=
  let odd := m.stack.size % 4 == 1
  let start := if odd then 1 else 0
  let pen := (m.stack.size / 4).fold (init := m.pen) fun i _ pen =>
    let k := start + 4 * i
    let across := if odd && i == 0 then m.at_ 0 else 0
    if horizontal then pen.curve (m.at_ k) across (m.at_ (k + 1)) (m.at_ (k + 2)) (m.at_ (k + 3)) 0
    else pen.curve across (m.at_ k) (m.at_ (k + 1)) (m.at_ (k + 2)) 0 (m.at_ (k + 3))
  { m with pen }.clear

/-- Applies an arithmetic operator to the top of the stack. -/
def arithmetic (m : Machine) (operator : Nat) : Machine :=
  let size := m.stack.size
  let x := m.at_ (size - 1)
  let y := m.at_ (size - 2)
  let bool (holds : Bool) : Float := if holds then 1 else 0
  let replace (count : Nat) (values : Array Float) : Machine :=
    { m with stack := m.stack.extract 0 (size - count) ++ values }
  match operator with
  | 3 => replace 2 #[bool (x != 0 && y != 0)]
  | 4 => replace 2 #[bool (x != 0 || y != 0)]
  | 5 => replace 1 #[bool (x == 0)]
  | 9 => replace 1 #[x.abs]
  | 10 => replace 2 #[y + x]
  | 11 => replace 2 #[y - x]
  | 12 => replace 2 #[y / x]
  | 14 => replace 1 #[-x]
  | 15 => replace 2 #[bool (x == y)]
  | 18 => replace 1 #[]
  | 20 =>
    let storage := if m.storage.isEmpty then .replicate 32 0 else m.storage
    { replace 2 #[] with storage := storage.setIfInBounds x.toUInt64.toNat y }
  | 21 => replace 1 #[m.storage.getD x.toUInt64.toNat 0]
  | 22 => replace 4 #[if y ≤ x then m.at_ (size - 4) else m.at_ (size - 3)]
  | 23 => replace 0 #[0.5]
  | 24 => replace 2 #[y * x]
  | 26 => replace 1 #[x.sqrt]
  | 27 => replace 0 #[x]
  | 28 => replace 2 #[x, y]
  | 29 => replace 1 #[m.at_ (size - 2 - (max 0 x).toUInt64.toNat)]
  | 30 =>
    let count := (max 0 y).toUInt64.toNat
    if count == 0 || size < count + 2 then replace 2 #[]
    else
      let shift := (x.toInt64.toInt.emod count).toNat
      let base := size - 2 - count
      { m with stack := m.stack.extract 0 base ++ m.stack.extract (size - 2 - shift) (size - 2)
          ++ m.stack.extract base (size - 2 - shift) }
  | _ => m

def flex (m : Machine) (operator : Nat) : Machine :=
  let a := m.at_
  let pen := match operator with
    | 34 => m.pen.curve (a 0) 0 (a 1) (a 2) (a 3) 0 |>.curve (a 4) 0 (a 5) (-a 2) (a 6) 0
    | 35 => m.pen.curve (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) |>.curve (a 6) (a 7) (a 8) (a 9) (a 10) (a 11)
    | 36 =>
      m.pen.curve (a 0) (a 1) (a 2) (a 3) (a 4) 0
        |>.curve (a 5) 0 (a 6) (a 7) (a 8) (-(a 1 + a 3 + a 7))
    | _ =>
      let dx := a 0 + a 2 + a 4 + a 6 + a 8
      let dy := a 1 + a 3 + a 5 + a 7 + a 9
      let (x, y) := if dx.abs > dy.abs then (a 10, -dy) else (-dx, a 10)
      m.pen.curve (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) |>.curve (a 6) (a 7) (a 8) (a 9) x y
  { m with pen }.clear

end Machine

/-- Subroutines are numbered from a bias that depends on how many there are. -/
def bias (count : Nat) : Int :=
  if count < 1240 then 107 else if count < 33900 then 1131 else 32768

mutual

/-- Runs a glyph's program, a Type 2 charstring. Its stack holds no more than the format allows. Only the last arguments of
an operator that starts a contour count, since some fonts leave others there. -/
partial def run (font : Cff) (routines : Spans) (position stop depth : Nat) (m : Machine) : Machine :=
  if position ≥ stop || m.finished || m.budget == 0 || m.stack.size > 513 then m
  else
    let m := { m with budget := m.budget - 1 }
    let data := font.data
    let byte := (byteAt data position).toNat
    let next := position + 1
    let continue_ (m : Machine) := run font routines next stop depth m
    let push (value : Float) (next : Nat) :=
      run font routines next stop depth { m with stack := m.stack.push value }
    if byte ≥ 32 then
      if byte < 247 then push (.ofInt ((byte : Int) - 139)) next
      else if byte < 251 then push (.ofNat ((byte - 247) * 256 + (byteAt data next).toNat + 108)) (next + 1)
      else if byte < 255 then
        push (.ofInt (-((byte - 251) * 256 + (byteAt data next).toNat + 108 : Int))) (next + 1)
      else push (.ofInt (signed16 data next) + .ofNat (word16 data (next + 2)) / 65536) (next + 4)
    else match byte with
      | 1 | 3 | 18 | 23 => continue_ m.countStems
      | 19 | 20 =>
        let m := m.countStems
        run font routines (next + (m.stems + 7) / 8) stop depth m
      | 21 =>
        let m := m.takeWidth (m.stack.size > 2)
        let last := m.stack.size - 1
        continue_ { m with pen := m.pen.move (m.at_ (last - 1)) (m.at_ last) }.clear
      | 22 =>
        let m := m.takeWidth (m.stack.size > 1)
        continue_ { m with pen := m.pen.move (m.at_ (m.stack.size - 1)) 0 }.clear
      | 4 =>
        let m := m.takeWidth (m.stack.size > 1)
        continue_ { m with pen := m.pen.move 0 (m.at_ (m.stack.size - 1)) }.clear
      | 5 => continue_ (m.lines 0 m.stack.size).clear
      | 6 => continue_ (m.alternatingLines true)
      | 7 => continue_ (m.alternatingLines false)
      | 8 => continue_ (m.curves 0 m.stack.size).clear
      | 24 =>
        let split := m.stack.size - 2
        continue_ ((m.curves 0 split).lines split m.stack.size).clear
      | 25 =>
        let split := m.stack.size - 6
        continue_ ((m.lines 0 split).curves split m.stack.size).clear
      | 26 => continue_ (m.levelCurves false)
      | 27 => continue_ (m.levelCurves true)
      | 30 => continue_ (m.turningCurves false)
      | 31 => continue_ (m.turningCurves true)
      | 10 => continue_ (call font routines routines depth m)
      | 29 => continue_ (call font font.globalRoutines routines depth m)
      | 11 => m
      | 14 =>
        let m := m.takeWidth (m.stack.size == 1 || m.stack.size == 5)
        let m := if m.stack.size ≥ 4 then accent font depth m else m
        { m with pen := m.pen.close, finished := true }
      | 28 => push (.ofInt (signed16 data next)) (next + 2)
      | 12 =>
        let operator := (byteAt data next).toNat
        let m := if 34 ≤ operator && operator ≤ 37 then m.flex operator else m.arithmetic operator
        run font routines (next + 1) stop depth m
      | _ => continue_ m.clear

partial def call (font : Cff) (called routines : Spans) (depth : Nat) (m : Machine) : Machine :=
  match depth, m.stack.back? with
  | depth + 1, some number =>
    let index := number.toInt64.toInt + bias called.size
    let m := { m with stack := m.stack.pop }
    match called[index.toNat]? with
    | some (start, stop) => run font routines start stop depth m
    | none => m
  | _, _ => { m with finished := true }

/-- Draws an accented letter that names its two parts by their `StandardEncoding` codes. -/
partial def accent (font : Cff) (depth : Nat) (m : Machine) : Machine :=
  match depth with
  | 0 => m
  | depth + 1 =>
    let draw (code : Float) (x y : Float) (m : Machine) : Machine :=
      let name := Encoding.standard.getD code.toUInt64.toNat ""
      match (font.names.findIdx? (· == name)).bind (font.charStrings[·]?) with
      | some (start, stop) =>
        let part := run font (font.localRoutines.getD 0 #[]) start stop depth
          { pen := { m.pen with x, y }, budget := m.budget }
        { m with pen := part.pen, budget := part.budget }
      | none => m
    draw (m.at_ 3) (m.at_ 0) (m.at_ 1) (draw (m.at_ 2) 0 0 m)

end

/-- The outline of a glyph, in the space `matrix` maps to text space. -/
def outline (font : Cff) (glyph : Nat) : Path :=
  match font.charStrings[glyph]? with
  | some (start, stop) =>
    let routines := font.localRoutines.getD (font.selection.getD glyph 0) #[]
    (run font routines start stop 12 {}).pen.close.path
  | none => #[]

def matrix (font : Cff) (glyph : Nat) : Matrix :=
  font.matrices.getD (font.selection.getD glyph 0) (.scale 0.001 0.001)

end Cff

end Pdf
