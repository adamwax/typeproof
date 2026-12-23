import Std.Data.HashMap

/-!
Detects ligature programs that never terminate, by the algorithm that PLtoTF and TFtoPL share.

When the cursor stands between `x` and `y`, let `f x y` be the character just left of the cursor
once it has moved past `y`. The program for a pair terminates exactly when `f` is defined there.
-/

namespace Font.LigatureLoop

/-- How a program step determines `f x y`, where `z` is the character it inserts. -/
private inductive Rule where
  | done
  | left
  | right
  | both
  | pending
deriving BEq, Inhabited

private structure Pair where
  x : Nat
  y : Nat
  rule : Rule
  z : Nat
deriving Inhabited

/-- The pairs that have a program step, each with the first step that applies to it. -/
structure Pairs where
  private entries : Array Pair := #[]
  private index : Std.HashMap (Nat × Nat) Nat := {}

/-- The left boundary, as a value for `x`. -/
def leftBoundary : Nat := 256

/-- Stands for the result of an endless computation. No pair has it on the left. -/
private def undefinedResult : Nat := 257

/--
Record a step from the program of `x` for the next character `y`. The answer is `false` when an
earlier step already covers the pair, which leaves this one without effect.
-/
def Pairs.insert (pairs : Pairs) (x y op remainder : Nat) : Bool × Pairs :=
  if pairs.index.contains (x, y) then
    (false, pairs)
  else
    let (rule, z) : Rule × Nat := match op with
      | 0 | 6 => (.done, remainder)
      | 5 | 11 => (.done, y)
      | 1 | 7 => (.left, remainder)
      | 2 => (.right, remainder)
      | 3 => (.both, remainder)
      | _ => (.done, y)
    (true, { entries := pairs.entries.push { x, y, rule, z }
             index := pairs.index.insert (x, y) pairs.entries.size })

private structure Search where
  entries : Array Pair
  loop : Option (Nat × Nat) := none

mutual

private partial def eval (index : Std.HashMap (Nat × Nat) Nat) (x y : Nat) : StateM Search Nat := do
  match index[(x, y)]? with
  | none => return y
  | some i => resolve index i

private partial def resolve (index : Std.HashMap (Nat × Nat) Nat) (i : Nat) : StateM Search Nat := do
  let { x, y, rule, z } := (← get).entries[i]!
  let finish (z : Nat) (rule : Rule) : StateM Search Unit :=
    modify fun s => { s with entries := s.entries.set! i { x, y, rule, z } }
  if rule == .done then
    return z
  finish z .pending
  let result ← match rule with
    | .left => eval index z y
    | .right => eval index x z
    | .both => eval index (← eval index x z) y
    | _ =>
      modify fun s => { s with loop := some (x, y) }
      pure undefinedResult
  finish result .done
  return result

end

/-- A pair whose program never terminates, if there is one. -/
def Pairs.findLoop (pairs : Pairs) : Option (Nat × Nat) :=
  let search : StateM Search Unit := do
    for i in [0:pairs.entries.size] do
      discard <| resolve pairs.index i
  (search.run { entries := pairs.entries }).2.loop

end Font.LigatureLoop
