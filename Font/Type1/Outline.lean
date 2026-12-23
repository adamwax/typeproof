import Font.Type1.Program
import Pdf.Outline

/-! Runs the charstrings of a Type 1 font to find what they draw. -/

namespace Font.Type1

open Pdf (OutlinePen Path Encoding)

/-- What a glyph draws, in the units of its font, with `y` upwards from the baseline. -/
structure Outline where
  /-- How far the glyph moves the pen. -/
  width : Float := 0
  path : Path := #[]
  /-- The subroutines that drew it. -/
  subrs : Array Nat := #[]
  /-- The glyphs it is made of, if it is an accented letter that consists of two others. -/
  parts : Array String := #[]
deriving Inhabited

private structure State where
  outline : Outline := {}
  pen : OutlinePen := {}
  /-- Where the glyph being drawn has its origin, which moves for an accent. -/
  originX : Float := 0
  originY : Float := 0
  /-- Where the glyph's left side bearing point is. -/
  bearing : Float := 0
  stack : Array Float := #[]
  /-- What a PostScript procedure left for `pop`, the first number to pop coming last. -/
  results : Array Float := #[]
  /-- The moves so far in a flex section, where they lead along two curves. -/
  flex : Option (Array (Float × Float)) := none

private abbrev M := ExceptT String (StateM State)

private def push (value : Float) : M Unit :=
  modify fun s => { s with stack := s.stack.push value }

private def pop : M Float := do
  let some value := (← get).stack.back? | throw "a command lacks an operand"
  modify fun s => { s with stack := s.stack.pop }
  return value

private def popNatural : M Nat := do
  let value ← pop
  if value < 0 || value != value.floor then throw s!"a command has the operand {value}"
  return value.toUInt64.toNat

/-- The operands of a command that clears the stack. -/
private def operands (count : Nat) : M (Vector Float count) := do
  let { stack, .. } ← get
  modify fun s => { s with stack := #[] }
  if h : count ≤ stack.size then
    return ⟨stack.extract (stack.size - count), by simp; omega⟩
  else throw "a command lacks operands"

private def draw (step : OutlinePen → OutlinePen) : M Unit :=
  modify fun s => { s with pen := step s.pen, stack := #[] }

private def move (dx dy : Float) : M Unit := do
  match (← get).flex with
  | some moves => modify fun s => { s with flex := some (moves.push (dx, dy)), stack := #[] }
  | none => draw (·.move dx dy)

private def setBearing (x y width : Float) : M Unit :=
  modify fun s => { s with
    bearing := x
    pen := { s.pen with x := s.originX + x, y := s.originY + y }
    outline := { s.outline with width } }

/-- Draws the two curves of a flex section. The first of its seven moves leads to a reference point, from
which the second goes on. -/
private def finishFlex : M Unit := do
  match (← get).flex with
  | some #[(rx, ry), (x₁, y₁), (x₂, y₂), (x₃, y₃), (x₄, y₄), (x₅, y₅), (x₆, y₆)] =>
    draw fun pen => (pen.curve (rx + x₁) (ry + y₁) x₂ y₂ x₃ y₃).curve x₄ y₄ x₅ y₅ x₆ y₆
    modify fun s => { s with flex := none }
  | _ => throw "a flex section does not have seven moves"

/-- Does what one of the font's PostScript procedures would do, as far as it affects the outline. -/
private def callOther (procedure : Nat) (arguments : Array Float) : M Unit := do
  let results ← match procedure, arguments with
    | 0, #[_, x, y] => finishFlex; pure #[y, x]
    | 1, _ => modify fun s => { s with flex := some #[] }; pure #[]
    | 2, _ | 12, _ | 13, _ => pure #[]
    | _, _ => pure arguments.reverse
  modify fun s => { s with results }

/-- Runs a charstring or a subroutine. The answer is whether it ended the glyph. -/
private def run (font : Type1) : (depth : Nat) → ByteArray → M Bool
  | 0, _ => throw "subroutines are nested too deeply"
  | depth + 1, code => do
    let mut position := 0
    while position < code.size do
      let byte (offset : Nat) : Float := (Pdf.Syntax.byteAt code (position + offset)).toFloat
      let first := Pdf.Syntax.byteAt code position
      if first ≥ 32 then
        let (value, size) :=
          if first ≤ 246 then (byte 0 - 139, 1)
          else if first ≤ 250 then ((byte 0 - 247) * 256 + byte 1 + 108, 2)
          else if first ≤ 254 then (-(byte 0 - 251) * 256 - byte 1 - 108, 2)
          else
            let value := ((byte 1 * 256 + byte 2) * 256 + byte 3) * 256 + byte 4
            (if value < 2147483648 then value else value - 4294967296, 5)
        push value
        position := position + size
        continue
      position := position + (if first == 12 then 2 else 1)
      match first with
      | 1 | 3 => discard <| operands 0
      | 4 => let a ← operands 1; move 0 a[0]
      | 5 => let a ← operands 2; draw (·.line a[0] a[1])
      | 6 => let a ← operands 1; draw (·.line a[0] 0)
      | 7 => let a ← operands 1; draw (·.line 0 a[0])
      | 8 => let a ← operands 6; draw (·.curve a[0] a[1] a[2] a[3] a[4] a[5])
      | 9 => draw (·.close)
      | 10 =>
        let index ← popNatural
        let some subr := font.subrs[index]? | throw s!"there is no subroutine {index}"
        modify fun s => { s with outline := { s.outline with subrs := s.outline.subrs.push index } }
        if ← run font depth subr then return true
      | 11 => return false
      | 12 =>
        match Pdf.Syntax.byteAt code (position - 1) with
        | 0 | 1 | 2 | 33 => discard <| operands 0
        | 6 =>
          let a ← operands 5
          let { originX, originY, bearing, outline := { width, .. }, .. } ← get
          let drawPart (code dx dy : Float) : M Unit := do
            let name := Encoding.standard.getD code.toUInt64.toNat ""
            let name := if name.isEmpty then ".notdef" else name
            let some charstring := font.charstring? name | throw s!"there is no glyph {name}"
            modify fun s => { s with
              originX := originX + dx, originY := originY + dy
              outline := { s.outline with parts := s.outline.parts.push name } }
            discard <| run font depth charstring
          drawPart a[3] 0 0
          drawPart a[4] (bearing + a[1] - a[0]) a[2]
          modify fun s => { s with outline := { s.outline with width } }
          return true
        | 7 => let a ← operands 4; setBearing a[0] a[1] a[2]
        | 12 =>
          let divisor ← pop
          push ((← pop) / divisor)
        | 16 =>
          let procedure ← popNatural
          let count ← popNatural
          let { stack, .. } ← get
          if stack.size < count then throw "a procedure lacks arguments"
          modify fun s => { s with stack := stack.shrink (stack.size - count) }
          callOther procedure (stack.extract (stack.size - count))
        | 17 =>
          let some value := (← get).results.back? | throw "a procedure has no result"
          modify fun s => { s with results := s.results.pop }
          push value
        | command => throw s!"there is no command 12 {command}"
      | 13 => let a ← operands 2; setBearing a[0] 0 a[1]
      | 14 => return true
      | 21 => let a ← operands 2; move a[0] a[1]
      | 22 => let a ← operands 1; move a[0] 0
      | 30 => let a ← operands 4; draw (·.curve 0 a[0] a[1] a[2] a[3] 0)
      | 31 => let a ← operands 4; draw (·.curve a[0] 0 a[1] a[2] 0 a[3])
      | command => throw s!"there is no command {command}"
    return false

/-- More than fonts need, whose subroutines go ten deep at most. -/
private def deepest : Nat := 20

/-- What the glyph called `name` draws, or `none` if the font lacks it. -/
def outline? (font : Type1) (name : String) : Option (Except String Outline) := do
  let charstring ← font.charstring? name
  let (outcome, s) := (run font deepest charstring).run {}
  return outcome.map fun _ => { s.outline with path := s.pen.close.path }

end Font.Type1
