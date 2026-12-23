namespace Web

/-- How items of a `Tree` are measured, and how measurements add up. -/
class Measure (α : Type) (σ : outParam Type) where
  zero : σ
  add : σ → σ → σ
  measure : α → σ

class LawfulMeasure (α : Type) {σ : outParam Type} (inst : outParam (Measure α σ)) : Prop where
  zero_add (a : σ) : inst.add inst.zero a = a
  add_zero (a : σ) : inst.add a inst.zero = a
  add_assoc (a b c : σ) : inst.add (inst.add a b) c = inst.add a (inst.add b c)

/--
A sequence of items kept in a height-balanced tree. Every node caches the total measure of the
items below it, so finding a position, splitting, and appending take logarithmic time.
-/
inductive Tree (α σ : Type) where
  | empty
  | leaf (item : α)
  | node (height : Nat) (total : σ) (left right : Tree α σ)
deriving Inhabited

namespace Tree

variable {α σ : Type}

def height : Tree α σ → Nat
  | empty => 0
  | leaf _ => 1
  | node height _ _ _ => height

def isEmpty : Tree α σ → Bool
  | empty => true
  | _ => false

def toList : Tree α σ → List α
  | empty => []
  | leaf item => [item]
  | node _ _ left right => left.toList ++ right.toList

@[specialize] def foldl {β : Type} (f : β → α → β) (init : β) : Tree α σ → β
  | empty => init
  | leaf item => f init item
  | node _ _ left right => right.foldl f (left.foldl f init)

def toArray (tree : Tree α σ) : Array α :=
  tree.foldl Array.push #[]

variable [Measure α σ]

@[inline] def total : Tree α σ → σ
  | empty => Measure.zero α
  | leaf item => Measure.measure item
  | node _ total _ _ => total

@[inline] def link (left right : Tree α σ) : Tree α σ :=
  node (max left.height right.height + 1) (Measure.add α left.total right.total) left right

/-- Links two trees whose heights differ by at most two, rotating when they differ by two. -/
@[specialize] def balance (left right : Tree α σ) : Tree α σ :=
  if left.height > right.height + 1 then
    match left with
    | node _ _ outer inner =>
      if outer.height ≥ inner.height then
        link outer (link inner right)
      else
        match inner with
        | node _ _ innerLeft innerRight => link (link outer innerLeft) (link innerRight right)
        | _ => link left right
    | _ => link left right
  else if right.height > left.height + 1 then
    match right with
    | node _ _ inner outer =>
      if outer.height ≥ inner.height then
        link (link left inner) outer
      else
        match inner with
        | node _ _ innerLeft innerRight => link (link left innerLeft) (link innerRight outer)
        | _ => link left right
    | _ => link left right
  else
    link left right

/-- Concatenates two trees, descending only as far as their heights differ. -/
@[specialize] def append (left right : Tree α σ) : Tree α σ :=
  match left, right with
  | empty, right => right
  | left, empty => left
  | left, right =>
    if left.height > right.height + 1 then
      match left with
      | node _ _ outer inner => balance outer (append inner right)
      | _ => link left right
    else if right.height > left.height + 1 then
      match right with
      | node _ _ inner outer => balance (append left inner) outer
      | _ => link left right
    else
      link left right
termination_by sizeOf left + sizeOf right

instance : Append (Tree α σ) where
  append := append

/-- The first item, and the tree without it. -/
@[specialize] def popFirst : Tree α σ → Option α × Tree α σ
  | empty => (none, empty)
  | leaf item => (some item, empty)
  | node _ _ left right =>
    match left.popFirst with
    | (some item, rest) => (some item, rest.append right)
    | (none, _) => right.popFirst

/-- The tree without its last item, and that item. -/
@[specialize] def popLast : Tree α σ → Tree α σ × Option α
  | empty => (empty, none)
  | leaf item => (empty, some item)
  | node _ _ left right =>
    match right.popLast with
    | (rest, some item) => (left.append rest, some item)
    | (_, none) => left.popLast

/--
Splits around the first item where `reached` holds of the measure up to and including that item.
`before` is the measure of everything to the left of the tree.
-/
@[specialize] def split (reached : σ → Bool) (before : σ) :
    Tree α σ → Tree α σ × Option α × Tree α σ
  | empty => (empty, none, empty)
  | leaf item =>
    if reached (Measure.add α before (Measure.measure item)) then
      (empty, some item, empty)
    else
      (leaf item, none, empty)
  | node _ _ left right =>
    let middle := Measure.add α before left.total
    if reached middle then
      let (first, item, rest) := left.split reached before
      (first, item, rest.append right)
    else
      let (first, item, rest) := right.split reached middle
      (left.append first, item, rest)

/-- The first item where `reached` holds of the measure up to and including it, with the measure of
everything before that item. -/
@[specialize] def find? (reached : σ → Bool) (before : σ) : Tree α σ → Option (σ × α)
  | empty => none
  | leaf item => if reached (Measure.add α before (Measure.measure item)) then some (before, item) else none
  | node _ _ left right =>
    let middle := Measure.add α before left.total
    if reached middle then left.find? reached before else right.find? reached middle

/-- Folds over the items from number `start` to `stop`, passing the measure before each. `count` says how many a measure
stands for. Those that it does not count are passed over. -/
@[specialize] def foldRange {β : Type} (count : σ → Nat) (start stop : Nat) (f : β → σ → α → β) (before : σ) (init : β) :
    Tree α σ → β
  | empty => init
  | leaf item => if isWithin (count before) (count (Measure.measure item)) then f init before item else init
  | node _ _ left right =>
    let init := if isWithin (count before) (count left.total) then left.foldRange count start stop f before init else init
    if isWithin (count before + count left.total) (count right.total) then
      right.foldRange count start stop f (Measure.add α before left.total) init
    else init
where
  @[inline] isWithin (first counted : Nat) : Bool := max start first < min stop (first + counted)

/-- Builds a balanced tree from the items in `[start, stop)`. -/
@[specialize] def ofRange (items : Array α) (start stop : Nat) (bound : stop ≤ items.size) :
    Tree α σ :=
  if empty : start ≥ stop then
    .empty
  else if single : start + 1 = stop then
    leaf items[start]
  else
    let middle := (start + stop) / 2
    link (ofRange items start middle (by omega)) (ofRange items middle stop bound)
termination_by stop - start

@[inline] def ofArray (items : Array α) : Tree α σ :=
  ofRange items 0 items.size (Nat.le_refl _)

end Tree

end Web
