import Collab.Review

/-! ### Rejecting everything that people suggest gives back the text from before -/

namespace Collab.Review

variable {done rest review : Review} {part : Part} {text : List Char}

@[simp]
theorem extent_nil : extent [] = 0 := rfl

@[simp]
theorem extent_cons : extent (part :: review) = part.length + extent review := by simp [extent]

@[simp]
theorem extent_append (first second : Review) : extent (first ++ second) = extent first + extent second := by
  simp [extent]

@[simp]
theorem extent_reverse (review : Review) : extent review.reverse = extent review := by
  simp [extent, List.sum_reverse]

/-! ### Putting parts together does not change what they mean -/

theorem before_append {first second : Review} {front back : List Char} (covers : extent first = front.length) :
    before (first ++ second) (front ++ back) = before first front ++ before second back := by
  induction first generalizing front with
  | nil =>
    obtain rfl : front = [] := List.length_eq_zero_iff.1 covers.symm
    rfl
  | cons part first ih =>
    cases part with
    | here count added =>
      simp only [extent_cons, Part.length] at covers
      have := ih (front := front.drop count) (by simp; omega)
      simp only [List.cons_append, before, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega), this]
    | struck words suggestion added =>
      simp only [extent_cons, Part.length, Nat.zero_add] at covers
      simp only [List.cons_append, before, List.append_assoc, ih covers]

theorem before_congr {first second : Review} (same : ∀ text, before first text = before second text) (front : Review)
    (text : List Char) : before (front ++ first) text = before (front ++ second) text := by
  induction front generalizing text with
  | nil => exact same text
  | cons part front ih => cases part <;> simp only [List.cons_append, before, ih]

theorem isNone_of_isSame {left right : Option Suggestion} (same : isSame left right) : left.isNone = right.isNone := by
  cases left <;> cases right <;> simp_all [isSame]

theorem isNone_latest (left right : Option Suggestion) : (latest left right).isNone = left.isNone := by
  cases left <;> cases right <;> rfl

theorem before_join (done : Review) (part : Part) (rest : Review) (text : List Char) :
    before ((join done part).reverse ++ rest) text = before (done.reverse ++ part :: rest) text := by
  unfold join
  split
  · split
    · next same =>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      refine before_congr (fun text => ?_) _ text
      simp only [before, isNone_latest, isNone_of_isSame same, List.drop_drop]
      split <;> simp [List.take_add, List.append_assoc]
    · simp
  · split
    · next same =>
      simp only [Bool.and_eq_true] at same
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      refine before_congr (fun text => ?_) _ text
      simp only [before, isNone_latest, isNone_of_isSame same.2]
      split <;> simp
    · simp
  · simp

theorem before_push (done : Review) (part : Part) (rest : Review) (text : List Char) :
    before ((push done part).reverse ++ rest) text = before (done.reverse ++ part :: rest) text := by
  unfold push
  split
  · exact before_congr (fun text => by simp [before]) _ text
  · exact before_congr (fun text => by simp [before]) _ text
  · split
    · simp only [List.reverse_cons, List.append_assoc, List.singleton_append, before_join]
      exact before_congr (fun text => by simp [before]) _ text
    · simp
  · exact before_join done part rest text

theorem extent_join (done : Review) (part : Part) : extent (join done part) = extent done + part.length := by
  unfold join
  split
  · split <;> simp [Part.length] <;> omega
  · split <;> simp [Part.length]
  · simp [Nat.add_comm]

theorem extent_push (done : Review) (part : Part) : extent (push done part) = extent done + part.length := by
  unfold push
  split
  · simp [Part.length]
  · simp [Part.length]
  · split <;> simp [extent_join, Part.length]
  · exact extent_join done part

theorem before_foldl_push (parts done rest : Review) (text : List Char) :
    before ((parts.foldl push done).reverse ++ rest) text = before (done.reverse ++ (parts ++ rest)) text := by
  induction parts generalizing done with
  | nil => rfl
  | cons part parts ih => rw [List.foldl_cons, ih, before_push, List.cons_append]

theorem extent_foldl_push (parts done : Review) : extent (parts.foldl push done) = extent done + extent parts := by
  induction parts generalizing done with
  | nil => rfl
  | cons part parts ih => rw [List.foldl_cons, ih, extent_push, extent_cons, Nat.add_assoc]

theorem before_plain (count : Nat) (text : List Char) : before [.here count none] text = text := by
  simp [before]

theorem before_finish (done rest : Review) (text : List Char) :
    before (finish done rest) text = before (done.reverse ++ rest) text := by
  unfold finish
  split
  · next count done =>
    rw [List.append_nil, List.reverse_cons]
    simpa using before_congr (first := []) (second := [.here count none]) (fun text => by simp [before]) done.reverse text
  · simp
  · rw [List.reverseAux_eq, before_push]

theorem extent_finish_le (done rest : Review) : extent (finish done rest) ≤ extent done + extent rest := by
  unfold finish
  split
  · simp
  · simp
  · simp [List.reverseAux_eq, extent_push, Nat.add_assoc]

theorem before_skip (count : Nat) (done rest : Review) (text : List Char) :
    before ((skip count done rest).1.reverse ++ (skip count done rest).2) text = before (done.reverse ++ rest) text := by
  fun_induction skip count done rest with
  | case1 => rfl
  | case2 count done =>
    rw [before_push]
    exact before_congr (before_plain _) _ text
  | case3 count done size added rest _ _ ih => rw [ih, before_push]
  | case4 count done size added rest _ more =>
    rw [before_push]
    refine before_congr (fun text => ?_) _ text
    obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le more)
    simp only [before, List.drop_drop]
    split <;> simp [Nat.add_assoc, List.take_add]
  | case5 count done part rest _ _ ih => rw [ih, before_push]

theorem extent_skip (count : Nat) (done rest : Review) :
    extent (skip count done rest).1 = extent done + count ∧ extent (skip count done rest).2 = extent rest - count := by
  fun_induction skip count done rest with
  | case1 => simp
  | case2 count done => simp [extent_push, Part.length]
  | case3 count done size added rest _ _ ih => simp [ih, extent_push, Part.length]; omega
  | case4 count done size added rest _ more => simp [extent_push, Part.length]; omega
  | case5 count done part rest _ isHere ih =>
    have : part.length = 0 := by
      cases part with
      | here size added => exact absurd rfl (isHere size added)
      | struck => rfl
    simp [ih, extent_push, this]

/-! ### Nobody who suggests something changes the text without it -/

theorem before_struck {struck : Review} (none : extent struck = 0) (rest : Review) (text : List Char) :
    before (struck ++ rest) text = before struck [] ++ before rest text :=
  before_append (front := []) none

theorem toList_cut {words these later : String} {count : Nat} (cut : Op.cut words count = (these, later)) :
    these.toList ++ later.toList = words.toList ∧ these.toList.length = these.length ∧
      these.length + later.length = words.length := by
  have chars := Op.toList_cut words count
  have sizes := Op.length_cut words count
  rw [cut] at chars sizes
  refine ⟨by rw [chars.1, chars.2, List.take_append_drop], String.length_toList, ?_⟩
  simp only at sizes
  omega

/-- However words are struck out, that is what they were before. -/
theorem strikeOut_spec {mine : Suggestion} {added : Option Suggestion} {again parts left : Review} {these : String}
    (struck : strikeOut mine added again these = (parts, left)) :
    extent parts = 0 ∧ before parts [] = if added.isNone then these.toList else [] := by
  induction again generalizing these parts left with
  | nil =>
    simp only [strikeOut, Prod.mk.injEq] at struck
    simp [← struck.1, Part.length, before]
  | cons part again ih =>
    cases part with
    | here => exact ih struck
    | struck words suggestion added' =>
      unfold strikeOut at struck
      generalize cut : Op.cut these words.length = cut' at struck
      obtain ⟨first, rest⟩ := cut'
      have chars := (toList_cut cut).1
      dsimp only at struck
      split at struck
      · obtain rfl := (Prod.mk.inj struck).1
        exact ih rfl
      · split at struck
        · split at struck
          · next empty =>
            obtain rfl := (Prod.mk.inj struck).1
            simp_all [Part.length, before]
          · obtain rfl := (Prod.mk.inj struck).1
            obtain ⟨none, same⟩ := ih (these := rest) rfl
            simp only [extent_cons, Part.length, none, before, same, ← chars, true_and, Nat.add_zero]
            split <;> simp
        · split at struck
          · obtain rfl := (Prod.mk.inj struck).1
            simp [Part.length, before]
          · obtain rfl := (Prod.mk.inj struck).1
            exact ih rfl

theorem extent_strike_go (mine : Suggestion) (again parts : Review) (words : Text) (done : Review) :
    extent (strike.go mine again parts words done) = extent done := by
  fun_induction strike.go mine again parts words done with
  | case1 => simp
  | case2 _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | case3 _ _ _ _ _ _ _ _ _ _ _ _ struck ih => simpa [List.reverseAux_eq, (strikeOut_spec struck).1] using ih
  | case4 _ part _ _ _ isHere ih =>
    have : part.length = 0 := by
      cases part with
      | here size added => exact absurd rfl (isHere size added)
      | struck => rfl
    simpa [this] using ih

theorem before_strike_go (mine : Suggestion) (again parts : Review) (words : Text) (done : Review) (none : extent done = 0)
    (covers : words.toString.toList.length ≤ extent parts) :
    before (strike.go mine again parts words done) [] = before done.reverse [] ++ before parts words.toString.toList := by
  fun_induction strike.go mine again parts words done with
  | case1 _ words done =>
    obtain empty : words.toString.toList = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 covers)
    simp [empty, before]
  | case2 _ count added parts words done these later split own ih =>
    have chars := words.toList_split count
    rw [split] at chars
    have isAdded : added.isNone = false := by cases added <;> simp_all
    rw [ih none (by rw [chars.2]; simp [Part.length] at covers ⊢; omega)]
    simp [before, isAdded, chars.2]
  | case3 _ count added parts words done these later split own out left struck ih =>
    have chars := words.toList_split count
    rw [split] at chars
    obtain ⟨noneOut, same⟩ := strikeOut_spec struck
    rw [ih (by simp [List.reverseAux_eq, none, noneOut]) (by rw [chars.2]; simp [Part.length] at covers ⊢; omega)]
    rw [List.reverseAux_eq, List.reverse_append, List.reverse_reverse, before_struck (by simpa using none), same]
    simp [before, chars.1, chars.2]
  | case4 _ part parts words done isHere ih =>
    cases part with
    | here size added => exact absurd rfl (isHere size added)
    | struck struck suggestion added =>
      rw [ih (by simpa [Part.length] using none) (by simpa [Part.length] using covers)]
      rw [List.reverse_cons, before_struck (by simpa using none)]
      simp [before]

theorem findStruck_go_spec {isIt : Suggestion → Bool} {words : String} {added now : Option Suggestion} {struck done : Review}
    {front back : Review} {suggestion : Suggestion}
    (found : findStruck?.go isIt words added struck done = some (front, (suggestion, now), back))
    (noneDone : extent done = 0) (noneStruck : extent struck = 0) :
    extent front = 0 ∧ extent back = 0 ∧
      before front [] ++ ((if now.isNone then words.toList else []) ++ before back []) = before (done.reverse ++ struck) [] := by
  fun_induction findStruck?.go isIt words added struck done with
  | case1 => contradiction
  | case2 rest done all suggestion added' start stop around =>
    simp only [Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := found
    have whole : start ++ words ++ stop = all := by
      split at around
      · unfold around? at around
        split at around
        · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at around
          obtain ⟨whole, rfl, rfl⟩ := around
          exact whole
        · contradiction
      · contradiction
    refine ⟨by simpa [Part.length] using noneDone, by simpa [Part.length] using noneStruck, ?_⟩
    rw [List.reverse_cons, before_struck (by simpa using noneDone), before_struck (by simpa using noneDone)]
    subst whole
    simp only [before]
    split <;> simp
  | case3 rest done all suggestion added' around ih =>
    have := ih found (by simpa [Part.length] using noneDone) (by simpa [Part.length] using noneStruck)
    simpa using this
  | case4 rest done part notStruck ih =>
    have := ih found (by simp only [extent_cons] at noneStruck ⊢; omega) (by simp only [extent_cons] at noneStruck; omega)
    simpa using this

theorem isNone_findStruck {isIt : Suggestion → Bool} {words : String} {added now : Option Suggestion} {struck front back : Review}
    {suggestion : Suggestion} (found : findStruck? isIt words added struck = some (front, (suggestion, now), back)) :
    now.isNone = added.isNone := by
  unfold findStruck? at found
  generalize [] = done at found
  fun_induction findStruck?.go isIt words added struck done with
  | case1 => contradiction
  | case2 rest done all suggestion added' start stop around =>
    simp only [Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨-, ⟨-, rfl⟩, -⟩ := found
    split at around
    · next same => exact isNone_of_isSame (Bool.and_eq_true_iff.1 same).2
    · contradiction
  | case3 _ _ _ _ _ _ ih => exact ih found
  | case4 _ _ _ _ ih => exact ih found

theorem findAgain_spec {suggestion own : Suggestion} {words : String} {added now : Option Suggestion} {struck front back : Review}
    (found : findAgain? suggestion words added struck = some (front, (own, now), back)) (none : extent struck = 0) :
    extent front = 0 ∧ extent back = 0 ∧
      before front [] ++ ((if now.isNone then words.toList else []) ++ before back []) = before struck [] := by
  unfold findAgain? at found
  cases first : findStruck? (·.id == suggestion.id) words added struck with
  | some this =>
    rw [first] at found
    obtain rfl := Option.some.inj found
    exact findStruck_go_spec first rfl none
  | none =>
    rw [first] at found
    exact findStruck_go_spec found rfl none

/-- What parts say that come after others. -/
theorem before_onto {done : Review} {shown : List Char} (covers : extent done = shown.length) (more : Review) (text : List Char) :
    before (done.reverse ++ more) (shown ++ text) = before done.reverse shown ++ before more text :=
  before_append (by simpa using covers)

theorem before_here {count : Nat} {text : List Char} (all : text.length = count) (added : Option Suggestion) :
    before [.here count added] text = if added.isNone then text else [] := by
  simp only [before, List.drop_of_length_le (Nat.le_of_eq all), List.append_nil]
  split
  · exact List.take_of_length_le (Nat.le_of_eq all)
  · rfl

theorem sit_spec {struck : Review} (none : extent struck = 0) (seat : Nat) (come : Review) (text : List Char) :
    extent (sit struck seat come) = extent come ∧
      (extent come = text.length → before (sit struck seat come) text =
        before (struck.take seat) [] ++ before come text ++ before (struck.drop seat) []) := by
  have halves : extent (struck.take seat) + extent (struck.drop seat) = extent struck := by
    rw [← extent_append, List.take_append_drop]
  refine ⟨by simp only [sit, extent_append]; omega, fun covers => ?_⟩
  have := before_append (second := struck.drop seat) (back := []) covers
  rw [List.append_nil] at this
  rw [sit, List.append_assoc, before_struck (by omega), this, List.append_assoc]

theorem comeBack_go_spec {mine? : Option Suggestion} {place : Place} {seat : Nat} {brings struck done : Review} {come : String}
    {isKnown : Bool} {shown : List Char} (covers : extent done = shown.length) (none : extent struck = 0) :
    extent (comeBack.go mine? place seat brings come struck done isKnown) = shown.length + come.length ∧
      (mine?.isSome → (isKnown = false → before done.reverse shown = []) →
        before (comeBack.go mine? place seat brings come struck done isKnown) (shown ++ come.toList) =
          before done.reverse shown ++ before struck []) := by
  have size (words : String) : words.toList.length = words.length := String.length_toList
  induction brings generalizing struck done come isKnown shown with
  | nil =>
    unfold comeBack.go
    dsimp only
    have more : extent (.here come.length mine? :: done) = (shown ++ come.toList).length := by
      simp [Part.length, covers, size, Nat.add_comm]
    have says (isMine : mine?.isSome) :
        before (Part.here come.length mine? :: done).reverse (shown ++ come.toList) = before done.reverse shown := by
      obtain ⟨mine, rfl⟩ := Option.isSome_iff_exists.1 isMine
      rw [List.reverse_cons, before_onto covers, before_here (size come)]
      simp
    split
    · refine ⟨by rw [List.reverseAux_eq, extent_append, extent_reverse, more, none, List.length_append, size, Nat.add_zero],
        fun isMine _ => ?_⟩
      have := before_onto more struck []
      rw [List.append_nil, says isMine] at this
      rw [List.reverseAux_eq, this]
    · next unknown =>
      obtain ⟨sizes, meaning⟩ := sit_spec none seat (Part.here come.length mine? :: done).reverse (shown ++ come.toList)
      refine ⟨by rw [sizes, extent_reverse, more, List.length_append, size], fun isMine known => ?_⟩
      have nothing := known (by simpa using unknown)
      have whole := before_struck (struck := struck.take seat)
        (by have := extent_append (struck.take seat) (struck.drop seat); rw [List.take_append_drop, none] at this; omega)
        (struck.drop seat) []
      rw [List.take_append_drop] at whole
      rw [meaning (by rw [extent_reverse, more]), says isMine, nothing, whole, List.append_nil, List.nil_append]
  | cons part brings ih =>
    cases part with
    | here count added =>
      unfold comeBack.go
      generalize cut : Op.cut come count = parts
      obtain ⟨these, later⟩ := parts
      obtain ⟨chars, -, sum⟩ := toList_cut cut
      dsimp only
      have total : (shown ++ these.toList).length + later.length = shown.length + come.length := by
        rw [List.length_append, size]; omega
      have onto (now : Option Suggestion) : extent (.here these.length now :: done) = (shown ++ these.toList).length := by
        simp [Part.length, covers, size, Nat.add_comm]
      split
      · have next := (ih (come := later) (isKnown := isKnown) (onto added) none).1
        exact ⟨by rw [next, total], fun isMine => by contradiction⟩
      · next mine =>
        have own (own : Suggestion) : before (Part.here these.length (some own) :: done).reverse (shown ++ these.toList) =
            before done.reverse shown := by
          rw [List.reverse_cons, before_onto covers, before_here (size these)]
          simp
        split
        · next suggestion _ =>
          split
          · next _ front it back found =>
            obtain ⟨_, now⟩ := it
            obtain ⟨noneFront, noneBack, spec⟩ := findStruck_go_spec found rfl none
            have added : now.isNone = false := isNone_findStruck found
            have next := ih (come := later) (isKnown := true)
              (done := .here these.length (some { suggestion with time := mine.time }) :: front.reverseAux done)
              (shown := shown ++ these.toList)
              (by simp [List.reverseAux_eq, Part.length, noneFront, covers, size, Nat.add_comm]) noneBack
            rw [List.append_assoc, chars, total] at next
            refine ⟨next.1, fun isMine _ => ?_⟩
            rw [next.2 isMine (by simp), List.reverse_cons, List.reverseAux_eq, List.reverse_append, List.reverse_reverse,
              List.append_assoc, before_onto covers, before_struck noneFront, before_here (size these)]
            simpa [added] using spec
          · have next := ih (come := later) (isKnown := isKnown) (onto (some { suggestion with time := mine.time })) none
            rw [List.append_assoc, chars, own, total] at next
            exact next
        · split
          · next front _ now back found =>
            obtain ⟨noneFront, noneBack, spec⟩ := findAgain_spec found none
            have next := ih (come := later) (isKnown := true) (done := .here these.length now :: front.reverseAux done)
              (shown := shown ++ these.toList)
              (by simp [List.reverseAux_eq, Part.length, noneFront, covers, size, Nat.add_comm]) noneBack
            rw [List.append_assoc, chars, total] at next
            refine ⟨next.1, fun isMine _ => ?_⟩
            rw [next.2 isMine (by simp), List.reverse_cons, List.reverseAux_eq, List.reverse_append, List.reverse_reverse,
              List.append_assoc, before_onto covers, before_struck noneFront, before_here (size these), List.append_assoc,
              List.append_assoc, spec]
          · have next := ih (come := later) (isKnown := isKnown) (onto (some mine)) none
            rw [List.append_assoc, chars, own, total] at next
            exact next
    | struck words suggestion added =>
      unfold comeBack.go
      dsimp only
      split
      · next front suggestion now back found =>
        obtain ⟨noneFront, noneBack, spec⟩ := findAgain_spec found none
        have next := ih (come := come) (isKnown := true) (done := .struck words suggestion now :: front.reverseAux done)
          (shown := shown) (by simp [List.reverseAux_eq, Part.length, noneFront, covers]) noneBack
        refine ⟨next.1, fun isMine _ => ?_⟩
        rw [next.2 isMine (by simp), List.reverse_cons, List.reverseAux_eq, List.reverse_append, List.reverse_reverse,
          List.append_assoc]
        have := before_onto covers (front ++ [.struck words suggestion now]) []
        rw [List.append_nil] at this
        rw [this, before_struck noneFront, List.append_assoc, List.append_assoc]
        simp only [before, List.append_nil]
        rw [spec]
      · split
        · next gone =>
          have next := ih (come := come) (isKnown := isKnown) (done := .struck words suggestion added :: done) (shown := shown)
            (by simpa [Part.length] using covers) none
          refine ⟨next.1, fun isMine => ?_⟩
          simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.1 isMine] at gone
        · exact ih covers none

/-- However characters come to a place, there is something about each of them, and about no others. -/
theorem extent_comeBack (mine? : Option Suggestion) (place : Place) {struck : Review} (none : extent struck = 0) (seat : Nat) :
    extent (comeBack mine? place struck seat) = place.come.length := by
  have := (comeBack_go_spec (mine? := mine?) (place := place) (seat := seat)
    (brings := mine?.elim place.brings fun mine => align mine place.isNew place.brings place.come struck) (come := place.come)
    (done := []) (shown := []) (isKnown := place.behind.any (comeBack.isThere struck)) rfl none).1
  simpa [comeBack] using this

/-- If they are only suggested, the text without what people suggest stays the same. -/
theorem before_comeBack (mine : Suggestion) (place : Place) {struck : Review} (none : extent struck = 0) (seat : Nat) :
    before (comeBack (some mine) place struck seat) place.come.toList = before struck [] := by
  have := (comeBack_go_spec (mine? := some mine) (place := place) (seat := seat)
    (brings := align mine place.isNew place.brings place.come struck) (come := place.come) (done := []) (shown := [])
    (isKnown := place.behind.any (comeBack.isThere struck)) rfl none).2 rfl fun _ => rfl
  simpa [comeBack, before] using this

/-- What is true of every place that an edit comes to. -/
structure Place.Sound (place : Place) : Prop where
  front : extent place.front = 0
  middle : extent place.middle = place.gone.toString.toList.length
  back : extent place.back = 0

/-- Afterwards, there is something about each of the characters that come, and about no others. -/
def Fits (rule : Place → Review) : Prop :=
  ∀ place, place.Sound → extent (rule place) = place.come.length

/-- Without what people suggest, the place is as it was. -/
def Keeps (rule : Place → Review) : Prop :=
  ∀ place, place.Sound →
    before (rule place) place.come.toList = before (place.front ++ place.middle ++ place.back) place.gone.toString.toList

theorem extent_struck {struck : Review} (all : ∀ part ∈ struck, part.isStruck) : extent struck = 0 := by
  induction struck with
  | nil => rfl
  | cons part struck ih =>
    have first := all part (List.mem_cons_self ..)
    have : part.length = 0 := by cases part <;> simp_all [Part.isStruck, Part.length]
    simp [this, ih fun part mem => all part (List.mem_cons_of_mem _ mem)]

theorem fits_edited (brings : Review) : Fits (edited brings) := by
  intro place sound
  have none (others : Review) :
      extent (place.front ++ place.middle.filter (fun part => others.any (isPartOf part)) ++ place.back) = 0 := by
    have middle : extent (place.middle.filter fun part => others.any (isPartOf part)) = 0 := extent_struck fun part mem => by
      have kept := (List.mem_filter.1 mem).2
      cases part <;> simp_all [isPartOf, Part.isStruck]
    simp [sound.front, sound.back, middle]
  unfold edited
  dsimp only
  split
  · next nothing => simpa [String.isEmpty_iff.1 nothing] using none _
  · exact extent_comeBack _ place (none _) _

theorem fits_merged : Fits merged := by
  intro place sound
  have middle := extent_struck (struck := place.middle.filter (·.isStruck)) (by simp)
  rw [merged, (sit_spec (by simp [sound.front, sound.back, middle]) _ _ []).1]
  simp [Part.length]

theorem suggested_spec (mine : Suggestion) (areApart mayJoin : Bool) (brings : Review) {place : Place} (sound : place.Sound) :
    extent (suggested mine areApart mayJoin brings place) = place.come.length ∧
      before (suggested mine areApart mayJoin brings place) place.come.toList =
        before (place.front ++ place.middle ++ place.back) place.gone.toString.toList := by
  have front := sound.front
  have back := sound.back
  unfold suggested
  dsimp only
  generalize (if areApart then _ else mine : Suggestion) = mine
  generalize ({ mine with id := _ } : Suggestion) = mine
  generalize place.missing brings _ = again
  have middle : extent (strike mine again place.middle place.gone) = 0 := extent_strike_go ..
  have none : extent (place.front ++ strike mine again place.middle place.gone ++ place.back) = 0 := by simp [front, back, middle]
  have same : before (place.front ++ strike mine again place.middle place.gone ++ place.back) [] =
      before (place.front ++ place.middle ++ place.back) place.gone.toString.toList := by
    have struck := before_strike_go mine again place.middle place.gone [] rfl (Nat.le_of_eq sound.middle.symm)
    have rest := before_append (first := place.middle) (second := place.back) (back := []) sound.middle
    rw [List.append_nil] at rest
    rw [List.append_assoc, List.append_assoc, before_struck front, before_struck front, before_struck middle, rest, strike, struck]
    simp [before]
  rw [← same]
  generalize place.front ++ strike mine again place.middle place.gone ++ place.back = struck at none
  split
  · next nothing =>
    obtain nothing : place.come = "" := by simpa using nothing
    simp [nothing, none]
  · exact ⟨extent_comeBack _ place none _, before_comeBack mine place none _⟩

theorem fits_suggested (mine : Suggestion) (areApart mayJoin : Bool) (brings : Review) :
    Fits (suggested mine areApart mayJoin brings) :=
  fun _ sound => (suggested_spec mine areApart mayJoin brings sound).1

theorem keeps_suggested (mine : Suggestion) (areApart mayJoin : Bool) (brings : Review) :
    Keeps (suggested mine areApart mayJoin brings) :=
  fun _ sound => (suggested_spec mine areApart mayJoin brings sound).2

/-! ### All of an edit -/

namespace Walk

variable {walk : Walk} {rule : Place → Review}

/-- The text without what people suggest, once the edit has made `shown` of the text up to where it is. -/
def Leads (walk : Walk) (shown : List Char) (text : List Char) : Prop :=
  extent walk.done = shown.length ∧
    before walk.done.reverse shown ++ before walk.rest walk.ahead.toString.toList = text

theorem extent_takeWhile_isStruck (review : Review) : extent (review.takeWhile (·.isStruck)) = 0 :=
  extent_struck (List.all_eq_true.1 List.all_takeWhile)

theorem extent_dropWhile_isStruck (review : Review) : extent (review.dropWhile (·.isStruck)) = extent review := by
  have := congrArg extent (List.takeWhile_append_dropWhile (p := (·.isStruck)) (l := review))
  rw [extent_append, extent_takeWhile_isStruck] at this
  omega

/-- What a place has before and after. -/
theorem put_spec (walk : Walk) (rule : Place → Review) (gone : Nat) (come : String)
    (inside : gone ≤ walk.ahead.toString.toList.length) :
    ∃ place : Place, place.Sound ∧ place.come = come ∧
      place.gone.toString.toList = walk.ahead.toString.toList.take gone ∧
      (walk.put rule gone come).ahead.toString.toList = walk.ahead.toString.toList.drop gone ∧
      (walk.put rule gone come).done = (rule place).foldl push walk.done ∧
      (∀ text, before (place.front ++ place.middle ++ place.back ++ (walk.put rule gone come).rest) text = before walk.rest text) ∧
      extent (walk.put rule gone come).rest = extent walk.rest - gone := by
  unfold put
  have chars := walk.ahead.toList_split gone
  have skipped := extent_skip gone [] (walk.rest.dropWhile (·.isStruck))
  have same := before_skip gone [] (walk.rest.dropWhile (·.isStruck))
  rw [extent_dropWhile_isStruck] at skipped
  have whole := List.takeWhile_append_dropWhile (p := (·.isStruck)) (l := walk.rest)
  refine ⟨_, ?_, rfl, chars.1, chars.2, rfl, ?_, ?_⟩
  · refine ⟨extent_takeWhile_isStruck _, ?_, ?_⟩
    · simp only [extent_reverse, skipped.1, chars.1, List.length_take, extent_nil]
      omega
    · dsimp only
      split
      · rfl
      · exact extent_takeWhile_isStruck _
  · intro text
    dsimp only
    rw [List.append_assoc, List.append_assoc]
    conv => rhs; rw [← whole]
    refine before_congr (fun text => ?_) _ text
    have same := same text
    rw [List.reverse_nil, List.nil_append] at same
    rw [← same]
    split
    · rw [List.nil_append]
    · rw [List.takeWhile_append_dropWhile]
  · dsimp only
    split
    · exact skipped.2
    · rw [extent_dropWhile_isStruck]; exact skipped.2

theorem put_leads {shown text : List Char} (keeps : Keeps rule) (fits : Fits rule) (leads : walk.Leads shown text)
    {gone : Nat} (inside : gone ≤ walk.ahead.toString.toList.length) (come : String) :
    (walk.put rule gone come).Leads (shown ++ come.toList) text ∧
      (walk.put rule gone come).ahead.toString.toList = walk.ahead.toString.toList.drop gone := by
  obtain ⟨covers, rfl⟩ := leads
  obtain ⟨place, sound, rfl, words, ahead, done, whole, _⟩ := walk.put_spec rule gone come inside
  refine ⟨⟨?_, ?_⟩, ahead⟩
  · rw [done, extent_foldl_push, fits place sound, covers, List.length_append, String.length_toList]
  · have size : extent (rule place) = place.come.toList.length := by rw [fits place sound, String.length_toList]
    have after := before_foldl_push (rule place) walk.done [] (shown ++ place.come.toList)
    rw [List.append_nil, List.append_nil, before_append (by simpa using covers), keeps place sound, words] at after
    have before' := before_append (first := place.front ++ place.middle ++ place.back)
      (second := (walk.put rule gone place.come).rest) (front := walk.ahead.toString.toList.take gone)
      (back := walk.ahead.toString.toList.drop gone)
      (by rw [← words]; simp [sound.front, sound.back, sound.middle])
    rw [List.take_append_drop, whole] at before'
    rw [done, after, ahead, List.append_assoc, ← before']

/-- What is struck out for something that is added before it can just as well come after that. -/
theorem gather_spec (walk : Walk) :
    walk.gather.ahead = walk.ahead ∧ extent walk.gather.done = extent walk.done ∧ extent walk.gather.rest = extent walk.rest ∧
      ∀ shown text, extent walk.done = shown.length →
        before walk.gather.done.reverse shown ++ before walk.gather.rest text =
          before walk.done.reverse shown ++ before walk.rest text := by
  unfold gather
  split
  · next part done given =>
    have none : extent (done.takeWhile (isBound walk.done)) = 0 := by
      refine extent_struck fun other mem => ?_
      have := List.all_eq_true.1 List.all_takeWhile other mem
      cases other <;> simp_all [isBound, Part.isStruck]
    have only (text : List Char) (all : text.length = part.length) :
        before [part] text = [] ∨ done.takeWhile (isBound walk.done) = [] := by
      rw [given]
      cases part with
      | struck => exact .inr (by rcases done with _ | ⟨_ | _, _⟩ <;> rfl)
      | here count added =>
        cases added with
        | none => exact .inr (by rcases done with _ | ⟨_ | _, _⟩ <;> rfl)
        | some own => exact .inl (before_here all _)
    dsimp only [bound]
    generalize isBound walk.done = isBound at *
    rw [given, List.tail_cons]
    have whole := List.takeWhile_append_dropWhile (p := isBound) (l := done)
    have sizes := congrArg extent whole
    rw [extent_append, none, Nat.zero_add] at sizes
    refine ⟨rfl, by simp [sizes], by simp [none], fun shown text covers => ?_⟩
    simp only [extent_cons] at covers
    obtain ⟨early, late, rfl, size⟩ : ∃ early late, shown = early ++ late ∧ early.length = extent done :=
      ⟨shown.take (extent done), shown.drop (extent done), (List.take_append_drop ..).symm,
        by rw [List.length_take]; omega⟩
    have all : late.length = part.length := by simp at covers; omega
    have first : before done.reverse early =
        before (done.dropWhile isBound).reverse early ++ before (done.takeWhile isBound).reverse [] := by
      conv => lhs; rw [← whole]
      have := before_append (first := (done.dropWhile isBound).reverse) (second := (done.takeWhile isBound).reverse)
        (front := early) (back := []) (by simp [sizes, size])
      rw [List.append_nil] at this
      rw [List.reverse_append, this]
    rw [List.reverse_cons, List.reverse_cons, before_append (by simp [sizes, size]), before_append (by simp [size]),
      before_struck (by simpa using none), first]
    rcases only late all with nothing | nothing <;> simp [nothing, before]
  · exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem replace_leads {shown text : List Char} (keeps : Keeps rule) (fits : Fits rule) (leads : walk.Leads shown text)
    {gone : Nat} (inside : gone ≤ walk.ahead.toString.toList.length) (come : String) :
    (walk.replace rule gone come).Leads (shown ++ come.toList) text ∧
      (walk.replace rule gone come).ahead.toString.toList = walk.ahead.toString.toList.drop gone := by
  unfold replace
  split
  · next nothing =>
    obtain ⟨rfl, rfl⟩ : gone = 0 ∧ come = "" := by simpa using nothing
    simpa using leads
  · split
    · exact put_leads keeps fits leads inside come
    · obtain ⟨ahead, sizes, -, same⟩ := walk.gather_spec
      rw [← ahead] at inside ⊢
      exact put_leads keeps fits ⟨sizes.trans leads.1, by rw [ahead, same _ _ leads.1, leads.2]⟩ inside come

theorem retain_leads {shown text : List Char} (leads : walk.Leads shown text) {count : Nat}
    (inside : count ≤ walk.ahead.toString.toList.length) :
    (walk.retain count).Leads (shown ++ walk.ahead.toString.toList.take count) text ∧
      (walk.retain count).ahead.toString.toList = walk.ahead.toString.toList.drop count := by
  obtain ⟨covers, rfl⟩ := leads
  have chars := walk.ahead.toList_split count
  have sizes := extent_skip count walk.done walk.rest
  have size : extent (walk.retain count).done.reverse = (shown ++ walk.ahead.toString.toList.take count).length := by
    simp only [retain, extent_reverse, sizes.1, covers, List.length_append, List.length_take]
    omega
  refine ⟨⟨by simpa using size, ?_⟩, chars.2⟩
  show before (walk.retain count).done.reverse _ ++ before (walk.retain count).rest (walk.ahead.split count).2.toString.toList = _
  rw [chars.2, ← before_append size, List.append_assoc, List.take_append_drop]
  show before ((skip count walk.done walk.rest).1.reverse ++ (skip count walk.done walk.rest).2) _ = _
  rw [before_skip, before_append (by simpa using covers)]

end Walk

theorem before_follow_go {rule : Place → Review} (keeps : Keeps rule) (fits : Fits rule) {op : Op} {gone : Nat} {come : String}
    {walk : Walk} {shown text after : List Char} (leads : walk.Leads shown text)
    (inside : gone ≤ walk.ahead.toString.toList.length) (applied : op.run (walk.ahead.toString.toList.drop gone) = some after) :
    before (follow.go rule op gone come walk) (shown ++ come.toList ++ after) = text := by
  induction op generalizing gone come walk shown after with
  | nil =>
    obtain ⟨⟨covers, same⟩, ahead⟩ := Walk.replace_leads keeps fits leads inside come
    obtain rfl := Option.some.inj applied
    rw [follow.go, before_finish, ← ahead, before_append (by simpa using covers)]
    exact same
  | cons step op ih =>
    cases step with
    | retain count =>
      have more := Op.inside_of_run_retain applied
      rw [Op.run, ite_eq_left more] at applied
      obtain ⟨rest, applied, rfl⟩ := Option.map_eq_some_iff.1 applied
      obtain ⟨leads, ahead⟩ := Walk.replace_leads keeps fits leads inside come
      rw [← ahead] at more applied ⊢
      obtain ⟨leads, ahead⟩ := Walk.retain_leads leads more
      have := ih (gone := 0) (come := "") leads (Nat.zero_le _) (by rw [ahead]; simpa using applied)
      simpa [follow.go] using this
    | insert words =>
      obtain ⟨rest, ran, rfl⟩ := Option.map_eq_some_iff.1 applied
      simpa [follow.go] using ih (come := come ++ words) leads inside ran
    | delete count =>
      have more := Op.inside_of_run_delete applied
      rw [Op.run, ite_eq_left more, List.drop_drop] at applied
      rw [List.length_drop] at more
      exact ih (gone := gone + count) leads (by omega) applied

/-- Whatever somebody suggests, the text without it stays the same. -/
theorem before_suggest (mine : Suggestion) (areApart mayJoin : Bool) (brings review : Review) {op : Op} {text after : Text}
    (applied : op.apply text = some after) :
    before (follow (suggested mine areApart mayJoin brings) op brings review text) after.toString.toList =
      before review text.toString.toList := by
  have := before_follow_go (keeps_suggested mine areApart mayJoin brings) (fits_suggested mine areApart mayJoin brings) (gone := 0)
    (come := "") (shown := [])
    (walk := { rest := review, ahead := text, brings }) (text := before review text.toString.toList) ⟨rfl, rfl⟩ (Nat.zero_le _)
    (by simpa using Op.apply_eq_some.1 applied)
  simpa [follow] using this

/-! ### Rejecting brings the text back that is without what is rejected -/

/-- `reject` without its accumulators, and without putting parts together. -/
def without (which : SuggestionId → Bool) : Review → Op × Review
  | [] => ([], [])
  | .here count added :: parts =>
    let (op, rest) := without which parts
    if added.any (reject.isOut which) then (.delete count :: op, rest)
    else (.retain count :: op, .here count added :: rest)
  | .struck words suggestion added :: parts =>
    let (op, rest) := without which parts
    if added.any (reject.isOut which) then (op, rest)
    else if reject.isOut which suggestion then (.insert words :: op, .here words.length added :: rest)
    else (op, .struck words suggestion added :: rest)

theorem foldl_reject (which : SuggestionId → Bool) (review : Review) (op : Op) (done : Review) (text : List Char) :
    let folded := review.foldl (reject.settle which) (op, done)
    (Op.run folded.1.reverse text = Op.run (op.reverse ++ (without which review).1) text) ∧
      before folded.2.reverse text = before (done.reverse ++ (without which review).2) text ∧
      extent folded.2 = extent done + extent (without which review).2 := by
  induction review generalizing op done with
  | nil => simp [without]
  | cons part review ih =>
    rw [List.foldl_cons]
    cases part with
    | here count added =>
      simp only [reject.settle, without]
      split
      · have := ih (Op.push op (.delete count)) done
        rwa [Op.run_push] at this
      · have := ih (Op.push op (.retain count)) (push done (.here count added))
        rw [Op.run_push, before_push, extent_push] at this
        simpa [Nat.add_assoc] using this
    | struck words suggestion added =>
      simp only [reject.settle, without]
      split
      · exact ih op done
      · split
        · have := ih (Op.push op (.insert words)) (push done (.here words.length added))
          rw [Op.run_push, before_push, extent_push] at this
          simpa [Nat.add_assoc] using this
        · have := ih op (push done (.struck words suggestion added))
          rw [before_push, extent_push] at this
          simpa [Nat.add_assoc] using this

theorem run_without (which : SuggestionId → Bool) {review : Review} {text : List Char} (inside : extent review ≤ text.length) :
    ∃ after, Op.run (without which review).1 text = some after ∧ before (without which review).2 after = before review text ∧
      extent (without which review).2 ≤ after.length := by
  induction review generalizing text with
  | nil => exact ⟨text, rfl, rfl, Nat.zero_le _⟩
  | cons part review ih =>
    cases part with
    | here count added =>
      simp only [extent_cons, Part.length] at inside
      obtain ⟨after, ran, same, fits⟩ := ih (text := text.drop count) (by simp; omega)
      have more : count ≤ text.length := by omega
      simp only [without]
      split
      · next out =>
        have isAdded : added.isNone = false := by cases added <;> simp_all
        exact ⟨after, by simp [Op.run, more, ran], by simp [before, isAdded, same], fits⟩
      · refine ⟨text.take count ++ after, by simp [Op.run, more, ran], ?_, ?_⟩
        · simp [before, same, Nat.min_eq_left more]
        · simp [Part.length, Nat.min_eq_left more, fits]
    | struck words suggestion added =>
      simp only [extent_cons, Part.length, Nat.zero_add] at inside
      obtain ⟨after, ran, same, fits⟩ := ih inside
      simp only [without]
      split
      · next out =>
        have isAdded : added.isNone = false := by cases added <;> simp_all
        exact ⟨after, ran, by simp [before, isAdded, same], fits⟩
      · split
        · have size : words.toList.length = words.length := String.length_toList
          refine ⟨words.toList ++ after, by simp [Op.run, ran], ?_, by simp [Part.length, size, fits]⟩
          simp [before, same, ← size]
        · exact ⟨after, ran, by simp [before, same], by simpa [Part.length] using fits⟩

/-- Rejecting some suggestions leaves the text without any the same. -/
theorem reject_spec (which : SuggestionId → Bool) {review : Review} {text : Text} (inside : extent review ≤ text.length) :
    ∃ after, (reject which review).1.apply text = some after ∧
      before (reject which review).2 after.toString.toList = before review text.toString.toList ∧
      extent (reject which review).2 ≤ after.length := by
  rw [Text.length_eq, ← String.length_toList] at inside
  obtain ⟨after, ran, same, fits⟩ := run_without which inside
  have folded := foldl_reject which review [] []
  refine ⟨.ofString (.ofList after), ?_, ?_, ?_⟩
  · rw [Op.apply_eq_some, Text.toString_ofString, String.toList_ofList]
    exact (folded _).1.trans ran
  · rw [Text.toString_ofString, String.toList_ofList, ← same]
    simp only [reject, before_finish, List.append_nil]
    exact (folded _).2.1
  · rw [Text.length_eq, ← String.length_toList, Text.toString_ofString, String.toList_ofList]
    refine Nat.le_trans (extent_finish_le _ _) (Nat.le_trans (Nat.le_of_eq ?_) fits)
    simpa using (folded []).2.2

/-- Whether parts say no more than how long the text is. -/
def IsPlain (done : Review) : Prop := done = [] ∨ ∃ count, done = [.here count none]

theorem IsPlain.push {done : Review} (plain : IsPlain done) (count : Nat) : IsPlain (push done (.here count none)) := by
  unfold Review.push
  split
  · exact plain
  · exact plain
  · contradiction
  · rcases plain with rfl | ⟨before, rfl⟩
    · exact .inr ⟨count, rfl⟩
    · exact .inr ⟨before + count, rfl⟩

theorem IsPlain.finish {done : Review} (plain : IsPlain done) : finish done [] = [] := by
  rcases plain with rfl | ⟨count, rfl⟩ <;> rfl

/-- Once everything is rejected, nobody suggests anything. -/
theorem reject_all (review : Review) : (reject (fun _ => true) review).2 = [] := by
  suffices ∀ op done, IsPlain done → IsPlain (review.foldl (reject.settle fun _ => true) (op, done)).2 from
    (this [] [] (.inl rfl)).finish
  induction review with
  | nil => exact fun _ _ plain => plain
  | cons part review ih =>
    intro op done plain
    rw [List.foldl_cons]
    cases part with
    | here count added =>
      cases added with
      | none => exact ih _ _ (plain.push count)
      | some => exact ih _ _ plain
    | struck words suggestion added =>
      cases added with
      | none => exact ih _ _ (plain.push words.length)
      | some => exact ih _ _ plain

/-- Rejecting everything gives back the text that is without what people suggest. -/
theorem apply_reject_all {review : Review} {text : Text} (inside : extent review ≤ text.length) :
    ((reject (fun _ => true) review).1.apply text).map (·.toString.toList) = some (before review text.toString.toList) := by
  obtain ⟨after, applied, same, _⟩ := reject_spec (fun _ => true) inside
  rw [reject_all] at same
  rw [applied, Option.map_some, ← same]
  rfl

/-! ### Accepting -/

theorem extent_foldl_accept (which : SuggestionId → Bool) (review done : Review) :
    extent (review.foldl (accept.settle which) done) = extent done + extent review := by
  induction review generalizing done with
  | nil => rfl
  | cons part review ih =>
    rw [List.foldl_cons, ih, extent_cons]
    cases part with
    | here count added => simp [accept.settle, extent_push, Part.length, Nat.add_assoc]
    | struck words suggestion added =>
      simp only [accept.settle, Part.length]
      split <;> simp [extent_push, Part.length]

/-- What people still suggest is about the same text. -/
theorem extent_accept (which : SuggestionId → Bool) (review : Review) : extent (accept which review) ≤ extent review := by
  refine Nat.le_trans (extent_finish_le _ _) ?_
  simp [extent_foldl_accept]

/-- Once everything is accepted, nobody suggests anything. -/
theorem accept_all (review : Review) : accept (fun _ => true) review = [] := by
  suffices ∀ done, IsPlain done → IsPlain (review.foldl (accept.settle fun _ => true) done) from (this [] (.inl rfl)).finish
  induction review with
  | nil => exact fun _ plain => plain
  | cons part review ih =>
    intro done plain
    rw [List.foldl_cons]
    cases part with
    | here count added => cases added <;> exact ih _ (plain.push count)
    | struck words suggestion added => exact ih _ plain

/-! ### No edit takes a review out of the text -/

namespace Walk

variable {walk : Walk} {rule : Place → Review}

/-- What is known of a review that is about no more than the text, once the edit has made so many characters of the new one. -/
def Within (walk : Walk) (shown : Nat) : Prop :=
  extent walk.done = shown ∧ extent walk.rest ≤ walk.ahead.toString.toList.length

theorem put_within {shown : Nat} (fits : Fits rule) (within : walk.Within shown) {gone : Nat}
    (inside : gone ≤ walk.ahead.toString.toList.length) (come : String) :
    (walk.put rule gone come).Within (shown + come.length) ∧
      (walk.put rule gone come).ahead.toString.toList = walk.ahead.toString.toList.drop gone := by
  obtain ⟨covers, bound⟩ := within
  obtain ⟨place, sound, rfl, _, ahead, done, _, rest⟩ := walk.put_spec rule gone come inside
  refine ⟨⟨by rw [done, extent_foldl_push, fits place sound, covers], ?_⟩, ahead⟩
  rw [rest, ahead, List.length_drop]
  omega

theorem replace_within {shown : Nat} (fits : Fits rule) (within : walk.Within shown) {gone : Nat}
    (inside : gone ≤ walk.ahead.toString.toList.length) (come : String) :
    (walk.replace rule gone come).Within (shown + come.length) ∧
      (walk.replace rule gone come).ahead.toString.toList = walk.ahead.toString.toList.drop gone := by
  unfold replace
  split
  · next nothing =>
    obtain ⟨rfl, rfl⟩ : gone = 0 ∧ come = "" := by simpa using nothing
    simpa using within
  · split
    · exact put_within fits within inside come
    · obtain ⟨ahead, sizes, rests, -⟩ := walk.gather_spec
      rw [← ahead] at inside ⊢
      exact put_within fits ⟨sizes.trans within.1, by rw [rests, ahead]; exact within.2⟩ inside come

theorem retain_within {shown : Nat} (within : walk.Within shown) {count : Nat} (inside : count ≤ walk.ahead.toString.toList.length) :
    (walk.retain count).Within (shown + count) ∧
      (walk.retain count).ahead.toString.toList = walk.ahead.toString.toList.drop count := by
  obtain ⟨covers, bound⟩ := within
  have chars := walk.ahead.toList_split count
  have sizes := extent_skip count walk.done walk.rest
  refine ⟨⟨by simp only [retain, sizes.1, covers], ?_⟩, chars.2⟩
  simp only [retain, sizes.2, chars.2, List.length_drop]
  omega

end Walk

theorem extent_follow_go {rule : Place → Review} (fits : Fits rule) {op : Op} {gone : Nat} {come : String} {walk : Walk}
    {shown : Nat} {after : List Char} (within : walk.Within shown) (inside : gone ≤ walk.ahead.toString.toList.length)
    (applied : op.run (walk.ahead.toString.toList.drop gone) = some after) :
    extent (follow.go rule op gone come walk) ≤ shown + come.length + after.length := by
  induction op generalizing gone come walk shown after with
  | nil =>
    obtain ⟨⟨covers, bound⟩, ahead⟩ := Walk.replace_within fits within inside come
    obtain rfl := Option.some.inj applied
    refine Nat.le_trans (extent_finish_le _ _) ?_
    rw [covers, ← ahead]
    omega
  | cons step op ih =>
    cases step with
    | retain count =>
      have more := Op.inside_of_run_retain applied
      rw [Op.run, ite_eq_left more] at applied
      obtain ⟨rest, ran, rfl⟩ := Option.map_eq_some_iff.1 applied
      obtain ⟨within, ahead⟩ := Walk.replace_within fits within inside come
      rw [← ahead] at more ran ⊢
      obtain ⟨within, ahead⟩ := Walk.retain_within within more
      have := ih (gone := 0) (come := "") within (Nat.zero_le _) (by rw [ahead]; simpa using ran)
      simp only [follow.go, List.length_append, List.length_take, Nat.min_eq_left more, String.length_empty] at this ⊢
      omega
    | insert words =>
      obtain ⟨rest, ran, rfl⟩ := Option.map_eq_some_iff.1 applied
      have := ih (come := come ++ words) within inside ran
      simp only [follow.go, List.length_append, String.length_append, String.length_toList] at this ⊢
      omega
    | delete count =>
      have more := Op.inside_of_run_delete applied
      rw [Op.run, ite_eq_left more, List.drop_drop] at applied
      rw [List.length_drop] at more
      exact ih (gone := gone + count) within (by omega) applied

theorem extent_follow {rule : Place → Review} (fits : Fits rule) (brings : Review) {review : Review} {op : Op} {text after : Text}
    (applied : op.apply text = some after) (inside : extent review ≤ text.length) :
    extent (follow rule op brings review text) ≤ after.length := by
  rw [Text.length_eq, ← String.length_toList] at inside ⊢
  have := extent_follow_go fits (gone := 0) (come := "") (shown := 0) (walk := { rest := review, ahead := text, brings })
    ⟨rfl, inside⟩ (Nat.zero_le _) (by simpa using Op.apply_eq_some.1 applied)
  simpa [follow] using this

end Collab.Review
