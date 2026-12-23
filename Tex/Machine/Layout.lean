import Tex.Machine.Procedures

/-!
# Variables, arrays and codes

A program says once which cells its variables and arrays take, with the command `layout`. The other commands here define
its numeric constants and the parts of its nodes.
-/

namespace Tex

variable {ε : Type}

/-- A global variable that holds an integer, in the program whose environment is an `ε`. -/
structure Global (ε : Type) where
  cell : Fin globalCells

namespace Global
@[always_inline, inline] def get (g : Global ε) : MachineM ε Int32 := .readGlobal g.cell
@[always_inline, inline] def set (g : Global ε) (v : Int32) : MachineM ε Unit := .writeGlobal g.cell v
@[always_inline, inline] def modify (g : Global ε) (f : Int32 → Int32) : MachineM ε Unit := do g.set (f (← g.get))
/-- `incr` -/
@[always_inline, inline] def incr (g : Global ε) : MachineM ε Unit := g.modify (· + 1)
/-- `decr` -/
@[always_inline, inline] def decr (g : Global ε) : MachineM ε Unit := g.modify (· - 1)
end Global

/-- A global variable that holds a truth value. -/
structure Flag (ε : Type) where
  cell : Fin globalCells

namespace Flag
@[always_inline, inline] def get (f : Flag ε) : MachineM ε Bool := return (← MachineM.readGlobal f.cell) != 0
@[always_inline, inline] def set (f : Flag ε) (v : Bool) : MachineM ε Unit := .writeGlobal f.cell (if v then 1 else 0)
end Flag

/-- An array of integers, indexed from 0. -/
structure Table (ε : Type) where
  base : UInt32
  size : Nat

namespace Table
@[always_inline, inline] def get (t : Table ε) (i : Int32) : MachineM ε Int32 := .readCell (t.base + i.toUInt32)
@[always_inline, inline] def set (t : Table ε) (i v : Int32) : MachineM ε Unit := .writeCell (t.base + i.toUInt32) v
@[always_inline, inline] def modify (t : Table ε) (i : Int32) (f : Int32 → Int32) : MachineM ε Unit := do
  t.set i (f (← t.get i))
end Table

open Lean in
/-- The value of a sum or product of numerals. -/
private partial def evalSize : Term → MacroM Nat
  | `($n:num) => return n.getNat
  | `(($e)) => evalSize e
  | `($a + $b) => return (← evalSize a) + (← evalSize b)
  | `($a * $b) => return (← evalSize a) * (← evalSize b)
  | e => Macro.throwErrorAt e "expected a numeral, a sum or a product"

open Lean in
/--
`layout from 0 (a b : Int32) (c : Bool) (d : Int32[10]) then rest` assigns consecutive cells to variables:
`a` and `b` are `Global`s, `c` is a `Flag`, `d` is a `Table` of ten cells, and `rest` is the first unused cell.
These three types are those of the namespace that the command is in.
-/
macro "layout " "from " first:term:max groups:((docComment)? "(" ident+ " : " term ")")* " then " rest:ident :
    command => do
  let mut commands := #[]
  let mut cell ← evalSize first
  for group in groups do
    let doc : Option (TSyntax `Lean.Parser.Command.docComment) := group.raw[0].getOptional?.map (⟨·⟩)
    for name in group.raw[2].getArgs do
      let name : Ident := ⟨name⟩
      let (type, value, size) ← match (⟨group.raw[4]⟩ : Term) with
        | `(Int32) => pure (mkIdent `Global, ← `(⟨$(quote cell), by decide⟩), 1)
        | `(Bool) => pure (mkIdent `Flag, ← `(⟨$(quote cell), by decide⟩), 1)
        | `(Int32[$size]) => do
          let size ← evalSize size
          pure (mkIdent `Table, ← `(⟨$(quote cell), $(quote size)⟩), size)
        | type => Macro.throwErrorAt type "expected Int32, Bool or Int32[size]"
      commands := commands.push (← `($[$doc:docComment]? abbrev $name : $type := $value))
      cell := cell + size
  commands := commands.push (← `(abbrev $rest : UInt32 := $(quote cell)))
  return ⟨mkNullNode commands⟩

open Lean in
/-- `codes 3 a b c` defines `a := 3`, `b := 4` and `c := 5`. -/
macro doc:(docComment)? "codes " first:num names:ident* : command => do
  let mut commands := #[]
  let mut code := first.getNat
  for name in names do
    commands := commands.push (← `($[$doc:docComment]? abbrev $name : Int32 := $(quote code)))
    code := code + 1
  return ⟨mkNullNode commands⟩

open Lean in
/-- `field width := right 1` defines `width p` and `setWidth p v` for the part `right` of word 1 of a node. -/
macro doc:(docComment)? "field " name:ident " := " part:ident offset:num : command => do
  let capitalised (n : Name) := mkIdent (.mkSimple ("set" ++ n.toString.capitalize))
  `($[$doc:docComment]?
    @[always_inline, inline] def $name (p : Int32) := $part (p + $offset)
    @[always_inline, inline] def $(capitalised name.getId) (p : Int32) := $(capitalised part.getId) (p + $offset))

end Tex
