import Collab.Rope

namespace Collab

instance Text.setoid : Setoid { rope : Rope // rope.Valid } where
  r left right := left.1.toList = right.1.toList
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Document text, stored as a rope. Texts are equal when their characters are, however the ropes are balanced. -/
def Text : Type := Quotient Text.setoid

namespace Text

def ofString (text : String) : Text :=
  .mk _ ⟨.ofString text, Rope.valid_ofString text⟩

def toString : Text → String :=
  Quotient.lift (·.1.toString) fun left right same => by
    rw [← String.toList_inj, Rope.toList_toString, Rope.toList_toString]
    exact same

/-- Tells this text from others, as far as 64 bits can: the FNV-1a hash of its letters in UTF-8. -/
def fingerprint (text : Text) : UInt64 :=
  text.toString.toUTF8.foldl (init := 0xcbf29ce484222325) fun hash byte => (hash ^^^ byte.toUInt64) * 0x100000001b3

/-- The number of Unicode scalar values. -/
def length : Text → Nat :=
  Quotient.lift (·.1.length) fun left right same => by
    rw [left.2.length_eq, right.2.length_eq]
    exact congrArg _ same

def append : Text → Text → Text :=
  Quotient.lift₂ (fun left right => .mk _ ⟨left.1.append right.1, left.2.append right.2⟩)
    fun left right left' right' sameLeft sameRight => Quotient.sound <| by
      show (left.1.append right.1).toList = (left'.1.append right'.1).toList
      rw [Rope.toList_append, Rope.toList_append]
      exact congr (congrArg _ sameLeft) sameRight

/-- The first `count` characters and the rest. -/
def split (text : Text) (count : Nat) : Text × Text :=
  text.lift (fun rope =>
    let parts := rope.1.split count
    (.mk _ ⟨parts.1, (rope.2.split count).1⟩, .mk _ ⟨parts.2, (rope.2.split count).2⟩))
    fun left right same => by
      have hl := Rope.toList_split left.2 count
      have hr := Rope.toList_split right.2 count
      have same : left.1.toList = right.1.toList := same
      refine Prod.ext (Quotient.sound ?_) (Quotient.sound ?_)
      · show (left.1.split count).1.toList = (right.1.split count).1.toList
        rw [hl.1, hr.1, same]
      · show (left.1.split count).2.toList = (right.1.split count).2.toList
        rw [hl.2, hr.2, same]

instance : Inhabited Text := ⟨ofString ""⟩
instance : Append Text := ⟨append⟩
instance : ToString Text := ⟨toString⟩
instance : Repr Text := ⟨fun text => reprPrec text.toString⟩

theorem toString_injective {left right : Text} (same : left.toString = right.toString) :
    left = right := by
  induction left using Quotient.ind with
  | _ left =>
    induction right using Quotient.ind with
    | _ right =>
      have same : left.1.toString = right.1.toString := same
      rw [← String.toList_inj, Rope.toList_toString, Rope.toList_toString] at same
      exact Quotient.sound same

instance : DecidableEq Text := fun left right =>
  decidable_of_iff (left.toString = right.toString) ⟨toString_injective, congrArg _⟩

@[simp]
theorem toString_ofString (text : String) : (ofString text).toString = text := by
  show (Rope.ofString text).toString = text
  rw [← String.toList_inj, Rope.toList_toString, Rope.toList_ofString]

@[simp]
theorem ofString_toString (text : Text) : ofString text.toString = text :=
  toString_injective (toString_ofString _)

@[simp]
theorem toString_append (left right : Text) :
    (left ++ right).toString = left.toString ++ right.toString := by
  induction left using Quotient.ind
  induction right using Quotient.ind
  rw [← String.toList_inj, String.toList_append]
  show (Rope.toString (Rope.append _ _)).toList = (Rope.toString _).toList ++ (Rope.toString _).toList
  simp only [Rope.toList_toString, Rope.toList_append]

theorem length_eq (text : Text) : text.length = text.toString.length := by
  induction text using Quotient.ind with
  | _ rope =>
    show rope.1.length = rope.1.toString.length
    rw [← String.length_toList, Rope.toList_toString, rope.2.length_eq]

theorem toList_split (text : Text) (count : Nat) :
    (text.split count).1.toString.toList = text.toString.toList.take count ∧
      (text.split count).2.toString.toList = text.toString.toList.drop count := by
  induction text using Quotient.ind with
  | _ rope =>
    show (rope.1.split count).1.toString.toList = rope.1.toString.toList.take count ∧
      (rope.1.split count).2.toString.toList = rope.1.toString.toList.drop count
    simp only [Rope.toList_toString]
    exact Rope.toList_split rope.2 count

end Text

end Collab
