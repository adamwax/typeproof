import Tex.Engine.Layout

/-!
# Tables of primitives

A table lists control sequences with their meanings. INITEX puts them into the hash table, and `printCmdChr` looks up
the name of a meaning.
-/

namespace Tex.Engine

/-- A control sequence that INITEX knows from the start, and what it means. -/
structure Primitive where
  name : String
  cmd : Int32
  chr : Int32

/-- The parameters in a region of `eqtb` that starts at `base`, in order. -/
def assignments (cmd : Int32) (base : Pointer) (names : List String) : Array Primitive :=
  (names.mapIdx fun k name => ⟨name, cmd, base + Int32.ofNat k⟩).toArray

end Tex.Engine
