import Web.Tree

namespace Web.Tree

variable {α σ : Type} [inst : Measure α σ]

def sum : List α → σ
  | [] => Measure.zero α
  | item :: rest => Measure.add α (Measure.measure item) (sum rest)

/-- Every cached total is the sum of the totals below it. -/
def Sound : Tree α σ → Prop
  | empty => True
  | leaf _ => True
  | node _ total left right =>
    total = Measure.add α left.total right.total ∧ left.Sound ∧ right.Sound

theorem sum_append [LawfulMeasure α inst] (a b : List α) :
    sum (a ++ b) = Measure.add α (sum a) (sum b) := by
  induction a with
  | nil => exact (LawfulMeasure.zero_add _).symm
  | cons item rest ih =>
    simp only [List.cons_append, sum, ih]
    exact (LawfulMeasure.add_assoc _ _ _).symm

theorem total_eq_sum [LawfulMeasure α inst] (tree : Tree α σ) (sound : tree.Sound) :
    tree.total = sum tree.toList := by
  induction tree with
  | empty => rfl
  | leaf item => exact (LawfulMeasure.add_zero _).symm
  | node height total left right ihLeft ihRight =>
    obtain ⟨cached, soundLeft, soundRight⟩ := sound
    show total = _
    rw [cached, ihLeft soundLeft, ihRight soundRight, toList, sum_append]

@[simp] theorem toList_link (left right : Tree α σ) :
    (link left right).toList = left.toList ++ right.toList := rfl

@[simp] theorem toList_balance (left right : Tree α σ) :
    (balance left right).toList = left.toList ++ right.toList := by
  unfold balance
  repeat' split
  all_goals simp [toList, List.append_assoc]

@[simp] theorem toList_append (left right : Tree α σ) :
    (left.append right).toList = left.toList ++ right.toList := by
  fun_induction append left right <;> simp_all [toList, List.append_assoc]

theorem sound_link {left right : Tree α σ} (hl : left.Sound) (hr : right.Sound) :
    (link left right).Sound := ⟨rfl, hl, hr⟩

theorem sound_balance {left right : Tree α σ} (hl : left.Sound) (hr : right.Sound) :
    (balance left right).Sound := by
  unfold balance
  repeat' split
  all_goals simp_all [Sound, link]

theorem sound_append {left right : Tree α σ} (hl : left.Sound) (hr : right.Sound) :
    (left.append right).Sound := by
  fun_induction append left right <;> simp_all [Sound, sound_link, sound_balance]

theorem toList_of_popFirst_none {tree : Tree α σ} (none : tree.popFirst.1 = none) :
    tree.toList = [] := by
  induction tree with
  | empty => rfl
  | leaf item => simp [popFirst] at none
  | node height total left right ihLeft ihRight =>
    simp only [popFirst] at none
    split at none
    · simp at none
    · simp_all [toList]

theorem toList_popFirst (tree : Tree α σ) :
    tree.popFirst.1.toList ++ tree.popFirst.2.toList = tree.toList := by
  induction tree with
  | empty => rfl
  | leaf item => rfl
  | node height total left right ihLeft ihRight =>
    simp only [popFirst]
    split
    · simp_all [toList, ← ihLeft]
    · next found => simp [toList, toList_of_popFirst_none (congrArg Prod.fst found), ihRight]

theorem sound_popFirst {tree : Tree α σ} (sound : tree.Sound) : tree.popFirst.2.Sound := by
  induction tree with
  | empty => trivial
  | leaf item => trivial
  | node height total left right ihLeft ihRight =>
    obtain ⟨_, soundLeft, soundRight⟩ := sound
    simp only [popFirst]
    split
    · exact sound_append (by simp_all) soundRight
    · exact ihRight soundRight

theorem toList_of_popLast_none {tree : Tree α σ} (none : tree.popLast.2 = none) :
    tree.toList = [] := by
  induction tree with
  | empty => rfl
  | leaf item => simp [popLast] at none
  | node height total left right ihLeft ihRight =>
    simp only [popLast] at none
    split at none
    · simp at none
    · simp_all [toList]

theorem toList_popLast (tree : Tree α σ) :
    tree.popLast.1.toList ++ tree.popLast.2.toList = tree.toList := by
  induction tree with
  | empty => rfl
  | leaf item => rfl
  | node height total left right ihLeft ihRight =>
    simp only [popLast]
    split
    · simp_all [toList, ← ihRight]
    · next found => simp [toList, toList_of_popLast_none (congrArg Prod.snd found), ihLeft]

theorem sound_popLast {tree : Tree α σ} (sound : tree.Sound) : tree.popLast.1.Sound := by
  induction tree with
  | empty => trivial
  | leaf item => trivial
  | node height total left right ihLeft ihRight =>
    obtain ⟨_, soundLeft, soundRight⟩ := sound
    simp only [popLast]
    split
    · exact sound_append soundLeft (by simp_all)
    · exact ihLeft soundLeft

theorem toList_split (tree : Tree α σ) (reached : σ → Bool) (before : σ) :
    let (first, item, rest) := tree.split reached before
    first.toList ++ item.toList ++ rest.toList = tree.toList := by
  induction tree generalizing before with
  | empty => rfl
  | leaf item => simp only [split]; split <;> rfl
  | node height total left right ihLeft ihRight =>
    simp only [split]
    split
    · have := ihLeft before
      simp only [toList_append, toList, ← this, List.append_assoc]
    · have := ihRight (Measure.add α before left.total)
      simp only [toList_append, toList, ← this, List.append_assoc]

theorem sound_split {tree : Tree α σ} (sound : tree.Sound) (reached : σ → Bool) (before : σ) :
    (tree.split reached before).1.Sound ∧ (tree.split reached before).2.2.Sound := by
  induction tree generalizing before with
  | empty => exact ⟨trivial, trivial⟩
  | leaf item => simp only [split]; split <;> exact ⟨trivial, trivial⟩
  | node height total left right ihLeft ihRight =>
    obtain ⟨_, soundLeft, soundRight⟩ := sound
    simp only [split]
    split
    · exact ⟨(ihLeft soundLeft before).1, sound_append (ihLeft soundLeft before).2 soundRight⟩
    · exact ⟨sound_append soundLeft (ihRight soundRight _).1, (ihRight soundRight _).2⟩

theorem toList_ofRange (items : Array α) (start stop : Nat) (bound : stop ≤ items.size) :
    (ofRange (σ := σ) items start stop bound).toList = (items.extract start stop).toList := by
  fun_induction ofRange items start stop bound with
  | case1 start stop bound empty =>
    simp [toList, Array.extract_empty_of_stop_le_start empty]
  | case2 start bound nonempty =>
    simp [toList, List.drop_eq_getElem_cons (l := items.toList) (i := start) bound]
  | case3 start stop bound nonempty multiple middle ihLeft ihRight =>
    simp only [toList_link, ihLeft, ihRight, ← Array.toList_append]
    congr 1
    rw [Array.extract_append_extract]
    congr 1 <;> omega

theorem sound_ofRange (items : Array α) (start stop : Nat) (bound : stop ≤ items.size) :
    (ofRange (σ := σ) items start stop bound).Sound := by
  fun_induction ofRange items start stop bound with
  | case1 => trivial
  | case2 => trivial
  | case3 _ _ _ _ _ _ ihLeft ihRight => exact sound_link ihLeft ihRight

@[simp] theorem toList_ofArray (items : Array α) :
    (ofArray (σ := σ) items).toList = items.toList := by
  simp [ofArray, toList_ofRange]

theorem sound_ofArray (items : Array α) : (ofArray (σ := σ) items).Sound :=
  sound_ofRange items 0 items.size (Nat.le_refl _)

end Web.Tree
