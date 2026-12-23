namespace Collab

/-- A balanced tree of short strings. Each node caches the number of characters below it. -/
inductive Rope where
  | leaf (text : String)
  | node (length depth : Nat) (left right : Rope)
deriving Inhabited

namespace Rope

/-- Leaves are merged up to this many characters. -/
def leafLimit : Nat := 1024

def length : Rope → Nat
  | leaf text => text.length
  | node length _ _ _ => length

def depth : Rope → Nat
  | leaf _ => 0
  | node _ depth _ _ => depth

def toList : Rope → List Char
  | leaf text => text.toList
  | node _ _ left right => left.toList ++ right.toList

def Valid : Rope → Prop
  | leaf _ => True
  | node length _ left right =>
    length = left.toList.length + right.toList.length ∧ left.Valid ∧ right.Valid

def pair (left right : Rope) : Rope :=
  node (left.length + right.length) (max left.depth right.depth + 1) left right

/-- Pairs two ropes whose depths differ by at most two, rotating once when they differ by two. -/
def balance (left right : Rope) : Rope :=
  if left.depth > right.depth + 1 then
    match left with
    | node _ _ outer inner =>
      if outer.depth ≥ inner.depth then pair outer (pair inner right)
      else match inner with
        | node _ _ near far => pair (pair outer near) (pair far right)
        | leaf _ => pair left right
    | leaf _ => pair left right
  else if right.depth > left.depth + 1 then
    match right with
    | node _ _ inner outer =>
      if outer.depth ≥ inner.depth then pair (pair left inner) outer
      else match inner with
        | node _ _ near far => pair (pair left near) (pair far outer)
        | leaf _ => pair left right
    | leaf _ => pair left right
  else pair left right

/-- Concatenation. The cost is proportional to the difference in depth. -/
def append : Rope → Rope → Rope
  | leaf left, leaf right =>
    if left.isEmpty then leaf right
    else if right.isEmpty then leaf left
    else if left.length + right.length ≤ leafLimit then leaf (left ++ right)
    else pair (leaf left) (leaf right)
  | leaf left, node length depth near far =>
    if left.isEmpty then node length depth near far
    else balance (append (leaf left) near) far
  | node length depth near far, leaf right =>
    if right.isEmpty then node length depth near far
    else balance near (append far (leaf right))
  | node leftLength leftDepth leftNear leftFar, node rightLength rightDepth rightNear rightFar =>
    if leftDepth > rightDepth + 1 then
      balance leftNear (append leftFar (node rightLength rightDepth rightNear rightFar))
    else if rightDepth > leftDepth + 1 then
      balance (append (node leftLength leftDepth leftNear leftFar) rightNear) rightFar
    else
      pair (node leftLength leftDepth leftNear leftFar) (node rightLength rightDepth rightNear rightFar)
termination_by left right => (left, right)

def split : Rope → Nat → Rope × Rope
  | leaf text, count =>
    let middle := text.toSlice.startPos.nextn count
    (leaf (text.toSlice.sliceTo middle).copy, leaf (text.toSlice.sliceFrom middle).copy)
  | node _ _ left right, count =>
    if count < left.length then
      let (before, after) := left.split count
      (before, append after right)
    else if count = left.length then (left, right)
    else
      let (before, after) := right.split (count - left.length)
      (append left before, after)

/-- Moves the front of a string into a balanced rope of the given number of half-full leaves. -/
def build (leaves : Nat) (rest : String.Slice) : Rope × String.Slice :=
  if leaves ≤ 1 then
    let middle := rest.startPos.nextn (leafLimit / 2)
    (leaf (rest.sliceTo middle).copy, rest.sliceFrom middle)
  else
    let (left, rest) := build (leaves / 2) rest
    let (right, rest) := build (leaves - leaves / 2) rest
    (pair left right, rest)

def ofString (text : String) : Rope :=
  let (rope, rest) := build ((text.length + leafLimit / 2 - 1) / (leafLimit / 2)) text.toSlice
  append rope (leaf rest.copy)

def appendTo (before : String) : Rope → String
  | leaf text => before ++ text
  | node _ _ left right => right.appendTo (left.appendTo before)

def toString (rope : Rope) : String :=
  rope.appendTo ""

theorem toList_pair (left right : Rope) : (pair left right).toList = left.toList ++ right.toList := by
  simp [pair, toList]

theorem toList_balance (left right : Rope) :
    (balance left right).toList = left.toList ++ right.toList := by
  fun_cases balance left right <;> simp [toList, toList_pair]

theorem toList_append (left right : Rope) :
    (append left right).toList = left.toList ++ right.toList := by
  fun_induction append left right <;> simp_all [toList, toList_pair, toList_balance]

theorem Valid.length_eq {rope : Rope} (valid : rope.Valid) : rope.length = rope.toList.length := by
  cases rope with
  | leaf text => exact String.length_toList.symm
  | node => simp [length, toList, valid.1]

theorem Valid.pair {left right : Rope} (hl : left.Valid) (hr : right.Valid) :
    (pair left right).Valid :=
  ⟨by rw [hl.length_eq, hr.length_eq], hl, hr⟩

theorem Valid.balance {left right : Rope} (hl : left.Valid) (hr : right.Valid) :
    (balance left right).Valid := by
  have valid_node {length depth left right} :
    (node length depth left right).Valid → left.Valid ∧ right.Valid := fun valid => valid.2
  fun_cases Rope.balance left right <;> grind [Valid.pair]

theorem Valid.append {left right : Rope} (hl : left.Valid) (hr : right.Valid) :
    (append left right).Valid := by
  have valid_node {length depth left right} :
    (node length depth left right).Valid → left.Valid ∧ right.Valid := fun valid => valid.2
  fun_induction Rope.append left right <;> grind [Valid.pair, Valid.balance, Valid]

theorem toList_leaf_sliceTo (text : String.Slice) (count : Nat) :
    (leaf (text.sliceTo (text.startPos.nextn count)).copy).toList = text.copy.toList.take count := by
  rw [← String.Slice.take_eq_sliceTo, toList, String.Slice.toList_copy_take]

theorem toList_leaf_sliceFrom (text : String.Slice) (count : Nat) :
    (leaf (text.sliceFrom (text.startPos.nextn count)).copy).toList = text.copy.toList.drop count := by
  rw [← String.Slice.drop_eq_sliceFrom, toList, String.Slice.toList_copy_drop]

theorem Valid.split {rope : Rope} (valid : rope.Valid) (count : Nat) :
    (rope.split count).1.Valid ∧ (rope.split count).2.Valid := by
  fun_induction Rope.split rope count <;> simp_all [Valid, Valid.append]

theorem toList_split {rope : Rope} (valid : rope.Valid) (count : Nat) :
    (rope.split count).1.toList = rope.toList.take count ∧
      (rope.split count).2.toList = rope.toList.drop count := by
  fun_induction Rope.split rope count with
  | case1 text count middle =>
    have before := toList_leaf_sliceTo text.toSlice count
    have after := toList_leaf_sliceFrom text.toSlice count
    rw [String.copy_toSlice] at before after
    exact ⟨before, after⟩
  | case2 length depth left right count lt before after eq ih =>
    have size := valid.2.1.length_eq
    have ⟨hb, ha⟩ := ih valid.2.1
    simp only [eq] at hb ha
    have := List.take_append_of_le_length (l₂ := right.toList) (show count ≤ left.toList.length by omega)
    have := List.drop_append_of_le_length (l₂ := right.toList) (show count ≤ left.toList.length by omega)
    simp_all [toList, toList_append]
  | case3 length depth left right =>
    have := valid.2.1.length_eq
    grind [toList]
  | case4 length depth left right count nlt ne before after eq ih =>
    have size := valid.2.1.length_eq
    have ⟨hb, ha⟩ := ih valid.2.2
    simp only [eq] at hb ha
    have past : left.toList.length ≤ count := by omega
    simp [toList, toList_append, hb, ha, List.take_append, List.drop_append, size,
      List.take_of_length_le past, past]

theorem build_spec (leaves : Nat) (rest : String.Slice) :
    (build leaves rest).1.Valid ∧
      (build leaves rest).1.toList ++ (build leaves rest).2.copy.toList = rest.copy.toList := by
  fun_induction build leaves rest with
  | case1 leaves rest few middle =>
    refine ⟨trivial, ?_⟩
    have before := toList_leaf_sliceTo rest (leafLimit / 2)
    have after := toList_leaf_sliceFrom rest (leafLimit / 2)
    rw [toList] at after
    rw [before, after, List.take_append_drop]
  | case2 leaves rest many left middle eqLeft right last eqRight ihLeft ihRight =>
    simp only [eqLeft] at ihLeft
    simp only [eqRight] at ihRight
    exact ⟨ihLeft.1.pair ihRight.1, by
      rw [toList_pair, List.append_assoc, ihRight.2, ihLeft.2]⟩

theorem valid_ofString (text : String) : (ofString text).Valid :=
  (build_spec _ _).1.append trivial

theorem toList_ofString (text : String) : (ofString text).toList = text.toList := by
  simp only [ofString, toList_append]
  rw [toList, (build_spec _ _).2, String.copy_toSlice]

theorem toList_appendTo (rope : Rope) (before : String) :
    (rope.appendTo before).toList = before.toList ++ rope.toList := by
  induction rope generalizing before <;> simp_all [appendTo, toList]

theorem toList_toString (rope : Rope) : rope.toString.toList = rope.toList := by
  simp [toString, toList_appendTo]

end Rope

end Collab
