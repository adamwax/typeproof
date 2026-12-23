import Std.Data.HashMap

/-!
What changed between two texts, line by line and word by word.

What two lists have in common is a matter of taste, so the search for it only suggests pairs. The
comparison is then made from the lists themselves, and it is proved here that both can be read off it
again, whatever the search came up with.
-/

namespace Web

/-- What became of a piece of text. -/
inductive Fate where
  | kept
  | gone
  | added
deriving BEq, DecidableEq, Hashable, Repr, Inhabited

namespace Diff

variable {α : Type}

/-! ### Lining two lists up -/

/-- What stands at one place when an old list and a new one are lined up. -/
inductive Step (α : Type) where
  | gone (old : α)
  | added (new : α)
  | both (old new : α)
deriving BEq, Repr, Inhabited

namespace Step

def old? : Step α → Option α
  | gone old | both old _ => some old
  | added _ => none

def new? : Step α → Option α
  | added new | both _ new => some new
  | gone _ => none

end Step

/-- Adds items that have no counterpart. -/
def pass (old new : List α) (out : Array (Step α)) : Array (Step α) :=
  out ++ old.map Step.gone ++ new.map Step.added

/--
Lines two lists up. Each of the skips says how many items of either list to pass before the next two
that belong together.
-/
def align (old new : List α) (skips : List (Nat × Nat)) (out : Array (Step α) := #[]) :
    Array (Step α) :=
  match skips with
  | [] => pass old new out
  | (oldSkip, newSkip) :: skips =>
    let out := pass (old.take oldSkip) (new.take newSkip) out
    match old.drop oldSkip, new.drop newSkip with
    | a :: old, b :: new => align old new skips (out.push (.both a b))
    | old, new => pass old new out

theorem pass_old (old new : List α) (out : Array (Step α)) :
    (pass old new out).toList.filterMap Step.old? = out.toList.filterMap Step.old? ++ old := by
  simp [pass, List.filterMap_map, Function.comp_def, Step.old?]

theorem pass_new (old new : List α) (out : Array (Step α)) :
    (pass old new out).toList.filterMap Step.new? = out.toList.filterMap Step.new? ++ new := by
  simp [pass, List.filterMap_map, Function.comp_def, Step.new?]

theorem align_old (old new : List α) (skips : List (Nat × Nat)) (out : Array (Step α)) :
    (align old new skips out).toList.filterMap Step.old? = out.toList.filterMap Step.old? ++ old := by
  induction skips generalizing old new out with
  | nil => simp [align, pass_old]
  | cons skip skips ih =>
    simp only [align]
    split
    · rename_i a old' b new' oldRest newRest
      simp [ih, pass_old, Step.old?, ← oldRest]
    · simp [pass_old]

theorem align_new (old new : List α) (skips : List (Nat × Nat)) (out : Array (Step α)) :
    (align old new skips out).toList.filterMap Step.new? = out.toList.filterMap Step.new? ++ new := by
  induction skips generalizing old new out with
  | nil => simp [align, pass_new]
  | cons skip skips ih =>
    simp only [align]
    split
    · rename_i a old' b new' oldRest newRest
      simp [ih, pass_new, Step.new?, ← newRest]
    · simp [pass_new]

/-! ### Finding what two lists have in common -/

/-- Gives equal items the same number, and others different ones. -/
def number [BEq α] [Hashable α] (old new : Array α) : Array Nat × Array Nat :=
  let add : Std.HashMap α Nat × Array Nat → α → Std.HashMap α Nat × Array Nat :=
    fun (known, out) item =>
      match known[item]? with
      | some id => (known, out.push id)
      | none => (known.insert item known.size, out.push known.size)
  let (known, old) := old.foldl add ({}, #[])
  let (_, new) := new.foldl add (known, #[])
  (old, new)

/-- The largest table that `best` fills in. -/
def tableLimit : Nat := 200000

/--
The pairs of a row and a column, both of them ascending, that are worth the most in all. Pairs worth
nothing are left out.
-/
def best (rows columns : Nat) (worth : Nat → Nat → Nat) : Array (Nat × Nat) := Id.run do
  let width := columns + 1
  -- What the best pairs from a row and a column on are worth.
  let mut table := Array.replicate ((rows + 1) * width) 0
  for i in [0:rows] do
    let row := rows - 1 - i
    for j in [0:columns] do
      let column := columns - 1 - j
      let here := worth row column
      let without := max table[(row + 1) * width + column]! table[row * width + column + 1]!
      let value := if here = 0 then without else max without (here + table[(row + 1) * width + column + 1]!)
      table := table.set! (row * width + column) value
  let mut pairs := #[]
  let mut row := 0
  let mut column := 0
  while row < rows && column < columns do
    let value := table[row * width + column]!
    if table[(row + 1) * width + column]! == value then row := row + 1
    else if table[row * width + column + 1]! == value then column := column + 1
    else
      pairs := pairs.push (row, column)
      row := row + 1
      column := column + 1
  return pairs

/-- The longest run of pairs that ascend on both sides, out of pairs that ascend on the first. -/
def ascending (pairs : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  -- The last pair of the best run of each length, by its place in the list counted from one.
  let mut ends : Array Nat := #[]
  -- What comes before each pair in its run, or zero.
  let mut before : Array Nat := #[]
  for (_, value) in pairs do
    let mut low := 0
    let mut high := ends.size
    while low < high do
      let middle := (low + high) / 2
      if pairs[ends[middle]! - 1]!.2 < value then low := middle + 1 else high := middle
    before := before.push (if low = 0 then 0 else ends[low - 1]!)
    ends := if low < ends.size then ends.set! low before.size else ends.push before.size
  let mut run := #[]
  let mut next := ends.back?.getD 0
  while next > 0 do
    run := run.push pairs[next - 1]!
    next := before[next - 1]!
  return run.reverse

/-- Part of an old list and of a new one, from a start up to a stop. -/
structure Stretch where
  old : Nat
  oldStop : Nat
  new : Nat
  newStop : Nat

/-- Where each item stands from `start` up to `stop`. -/
def places (items : Array Nat) (start stop : Nat) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut places := {}
  for index in [start:stop] do
    places := places.alter items[index]! fun known => some ((known.getD #[]).push index)
  return places

/-- Pairs of equal items to go by: the ones that stand once on either side, or if there are none, the
ones that stand equally often on both. -/
def guides (old new : Array Nat) (tells : Nat → Bool) (stretch : Stretch) : Array (Nat × Nat) := Id.run do
  let mine := places old stretch.old stretch.oldStop
  let theirs := places new stretch.new stretch.newStop
  let mut once := #[]
  let mut often := #[]
  let mut passed : Std.HashMap Nat Nat := {}
  for index in [stretch.old:stretch.oldStop] do
    let item := old[index]!
    if tells item then
      if let some others := theirs[item]? then
        if (mine[item]?.map (·.size)) == some others.size then
          let turn := passed.getD item 0
          passed := passed.insert item (turn + 1)
          often := often.push (index, others[turn]!)
          if others.size = 1 then once := once.push (index, others[turn]!)
  return if once.isEmpty then often else once

/--
Pairs up equal items: first at both ends, then around the ones to go by, and what is left in the best way
there is, if it is not too much. Only items that `tells` holds for lead the way.
-/
partial def match_ (old new : Array Nat) (tells : Nat → Bool) (stretch : Stretch)
    (pairs : Array (Nat × Nat) := #[]) : Array (Nat × Nat) := Id.run do
  let mut { old := a, oldStop := aStop, new := b, newStop := bStop } := stretch
  let mut pairs := pairs
  while a < aStop && b < bStop && old[a]! == new[b]! do
    pairs := pairs.push (a, b)
    a := a + 1
    b := b + 1
  while a < aStop && b < bStop && old[aStop - 1]! == new[bStop - 1]! do
    aStop := aStop - 1
    bStop := bStop - 1
  if a < aStop && b < bStop then
    let guides := ascending (guides old new tells { old := a, oldStop := aStop, new := b, newStop := bStop })
    if !guides.isEmpty then
      let mut x := a
      let mut y := b
      for (i, j) in guides do
        pairs := (match_ old new tells { old := x, oldStop := i, new := y, newStop := j } pairs).push (i, j)
        x := i + 1
        y := j + 1
      pairs := match_ old new tells { old := x, oldStop := aStop, new := y, newStop := bStop } pairs
    else if (aStop - a) * (bStop - b) ≤ tableLimit then
      let first := a
      let second := b
      let found := best (aStop - a) (bStop - b) fun i j =>
        let item := old[first + i]!
        if item == new[second + j]! then (if tells item then 4 else 1) else 0
      pairs := pairs ++ found.map fun (i, j) => (first + i, second + j)
  for index in [0:stretch.oldStop - aStop] do
    pairs := pairs.push (aStop + index, bStop + index)
  return pairs

/-- How many items to pass before each pair. -/
def skips (pairs : Array (Nat × Nat)) : List (Nat × Nat) :=
  (pairs.foldl (init := ((#[] : Array (Nat × Nat)), 0, 0)) fun (out, old, new) (i, j) =>
    (out.push (i - old, j - new), i + 1, j + 1)).1.toList

/-- Lines up two lists by the items that are equal. -/
def compare [BEq α] [Hashable α] (tells : α → Bool) (old new : List α) : Array (Step α) :=
  let (olds, news) := (old.toArray, new.toArray)
  let (oldIds, newIds) := number olds news
  let telling := (olds.zip oldIds ++ news.zip newIds).foldl (init := ({} : Std.HashSet Nat))
    fun telling (item, id) => if tells item then telling.insert id else telling
  align old new <| skips <| match_ oldIds newIds telling.contains
    { old := 0, oldStop := olds.size, new := 0, newStop := news.size }

/-! ### Words -/

/-- Whether a character is a letter or digit of a script that has spaces between its words. -/
def isLetter (c : Char) : Bool :=
  c.isAlphanum || (0x80 ≤ c.toNat && c.toNat < 0x2E80)

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

/-- Whether `c` goes on with what `first` began: a word, a blank, or a command of TeX. -/
def goesOn (first c : Char) : Bool :=
  if first == '\\' then c.isAlpha
  else if isBlank first then isBlank c
  else isLetter first && isLetter c

/-- Splits a line into words, blanks, and single marks. -/
def words (line : String) : List String :=
  (go line.toList #[]).toList
where
  go (line : List Char) (out : Array String) : Array String :=
    match line with
    | [] => out
    | c :: rest =>
      go (rest.dropWhile (goesOn c)) (out.push (String.ofList (c :: rest.takeWhile (goesOn c))))
  termination_by line.length
  decreasing_by
    have := (List.dropWhile_suffix (goesOn c) (l := rest)).length_le
    simp only [List.length_cons]
    omega

theorem join_words (line : String) : String.join (words line) = line := by
  have go (rest : List Char) (out : Array String) :
      String.join (words.go rest out).toList = String.join out.toList ++ String.ofList rest := by
    induction rest, out using words.go.induct with
    | case1 out => simp [words.go]
    | case2 out c rest ih =>
      rw [words.go, ih]
      have : rest.takeWhile (goesOn c) ++ rest.dropWhile (goesOn c) = rest :=
        List.takeWhile_append_dropWhile
      simp only [Array.toList_push, String.join_append, String.join_cons, String.join_nil,
        String.append_empty, String.append_assoc, ← String.ofList_append, List.cons_append, this]
  simp [words, go]

/-- Whether a line or a word says more than a blank or a mark does. -/
def tells (text : String) : Bool :=
  text.any fun c => isLetter c || 0x2E80 ≤ c.toNat

/-! ### A line whose words changed -/

/-- Words that stayed, and what was changed after them. -/
structure Run where
  kept : String := ""
  gone : String := ""
  added : String := ""
deriving BEq, Repr, Inhabited

namespace Run

def old (run : Run) : String := run.kept ++ run.gone

def new (run : Run) : String := run.kept ++ run.added

/-- Whether something else took the place of what was there. -/
def replaces (run : Run) : Bool := !run.gone.isEmpty && !run.added.isEmpty

end Run

/-- The runs so far, and the last one, which can still grow. -/
structure Runs where
  done : Array Run := #[]
  last : Run := {}
deriving Inhabited

namespace Runs

def old (runs : Runs) : String := String.join (runs.done.toList.map Run.old) ++ runs.last.old

def new (runs : Runs) : String := String.join (runs.done.toList.map Run.new) ++ runs.last.new

def all (runs : Runs) : Array Run := runs.done.push runs.last

def step (runs : Runs) : Step String → Runs
  | .gone word => { runs with last := { runs.last with gone := runs.last.gone ++ word } }
  | .added word => { runs with last := { runs.last with added := runs.last.added ++ word } }
  | .both old new =>
    if old = new then
      if runs.last.gone = "" ∧ runs.last.added = "" then
        { runs with last := { runs.last with kept := runs.last.kept ++ old } }
      else { done := runs.done.push runs.last, last := { kept := old } }
    else { runs with
      last := { runs.last with gone := runs.last.gone ++ old, added := runs.last.added ++ new } }

/-- Adds a run. When only a blank or a mark stands between two replaced words, that is not worth telling
apart, so they become one. -/
def join (runs : Runs) (run : Run) : Runs :=
  if runs.last.replaces && run.replaces && !tells run.kept && run.kept.length ≤ 2 then
    { runs with last := { runs.last with
      gone := runs.last.gone ++ run.old, added := runs.last.added ++ run.new } }
  else { done := runs.done.push runs.last, last := run }

theorem step_old (runs : Runs) (step : Step String) :
    (runs.step step).old = runs.old ++ step.old?.getD "" := by
  cases step with
  | gone => simp [Runs.step, old, Run.old, Step.old?, String.append_assoc]
  | added => simp [Runs.step, old, Run.old, Step.old?]
  | both a b =>
    simp only [Runs.step, Step.old?]
    split
    · split
      · simp_all [old, Run.old, String.append_assoc]
      · simp [old, Run.old, String.append_assoc]
    · simp [old, Run.old, String.append_assoc]

theorem step_new (runs : Runs) (step : Step String) :
    (runs.step step).new = runs.new ++ step.new?.getD "" := by
  cases step with
  | gone => simp [Runs.step, new, Run.new, Step.new?]
  | added => simp [Runs.step, new, Run.new, Step.new?, String.append_assoc]
  | both a b =>
    simp only [Runs.step, Step.new?]
    split
    · split
      · simp_all [new, Run.new, String.append_assoc]
      · simp_all [new, Run.new, String.append_assoc]
    · simp [new, Run.new, String.append_assoc]

theorem join_old (runs : Runs) (run : Run) : (runs.join run).old = runs.old ++ run.old := by
  simp only [join]
  split <;> simp [old, Run.old, String.append_assoc]

theorem join_new (runs : Runs) (run : Run) : (runs.join run).new = runs.new ++ run.new := by
  simp only [join]
  split <;> simp [new, Run.new, String.append_assoc]

end Runs

/-- Compares two forms of a line word by word. -/
def compareWords (old new : String) : Array Run :=
  let runs := (compare tells (words old) (words new)).foldl Runs.step {}
  (runs.all.foldl Runs.join {}).all

theorem join_filterMap (pick : Step String → Option String) (steps : List (Step String)) :
    String.join (steps.map fun step => (pick step).getD "") = String.join (steps.filterMap pick) := by
  induction steps with
  | nil => rfl
  | cons step steps ih => cases picked : pick step <;> simp [picked, ih]

theorem compareWords_old (old new : String) :
    String.join ((compareWords old new).toList.map Run.old) = old := by
  have steps (steps : List (Step String)) (runs : Runs) :
      (steps.foldl Runs.step runs).old = runs.old ++ String.join (steps.filterMap Step.old?) := by
    rw [← join_filterMap]
    induction steps generalizing runs with
    | nil => simp
    | cons step steps ih => simp [ih, Runs.step_old, String.append_assoc]
  have joins (list : List Run) (runs : Runs) :
      (list.foldl Runs.join runs).old = runs.old ++ String.join (list.map Run.old) := by
    induction list generalizing runs with
    | nil => simp
    | cons run list ih => simp [ih, Runs.join_old, String.append_assoc]
  have all (runs : Runs) : String.join (runs.all.toList.map Run.old) = runs.old := by
    simp [Runs.all, Runs.old]
  have start : ({} : Runs).old = "" := by simp [Runs.old, Run.old]
  rw [compareWords, all, ← Array.foldl_toList, joins, all, ← Array.foldl_toList, steps, start, compare, align_old]
  simp [join_words]

theorem compareWords_new (old new : String) :
    String.join ((compareWords old new).toList.map Run.new) = new := by
  have steps (steps : List (Step String)) (runs : Runs) :
      (steps.foldl Runs.step runs).new = runs.new ++ String.join (steps.filterMap Step.new?) := by
    rw [← join_filterMap]
    induction steps generalizing runs with
    | nil => simp
    | cons step steps ih => simp [ih, Runs.step_new, String.append_assoc]
  have joins (list : List Run) (runs : Runs) :
      (list.foldl Runs.join runs).new = runs.new ++ String.join (list.map Run.new) := by
    induction list generalizing runs with
    | nil => simp
    | cons run list ih => simp [ih, Runs.join_new, String.append_assoc]
  have all (runs : Runs) : String.join (runs.all.toList.map Run.new) = runs.new := by
    simp [Runs.all, Runs.new]
  have start : ({} : Runs).new = "" := by simp [Runs.new, Run.new]
  rw [compareWords, all, ← Array.foldl_toList, joins, all, ← Array.foldl_toList, steps, start, compare, align_new]
  simp [join_words]

/-! ### Lines -/

/-- A line of the comparison. -/
inductive Row where
  | same (line : String)
  | gone (line : String)
  | added (line : String)
  | changed (runs : Array Run)
deriving BEq, Repr, Inhabited

namespace Row

def old? : Row → Option String
  | same line | gone line => some line
  | added _ => none
  | changed runs => some (String.join (runs.toList.map Run.old))

def new? : Row → Option String
  | same line | added line => some line
  | gone _ => none
  | changed runs => some (String.join (runs.toList.map Run.new))

def ofStep : Step String → Row
  | .gone line => .gone line
  | .added line => .added line
  | .both old new => if old = new then .same old else .changed (compareWords old new)

theorem ofStep_old (step : Step String) : (ofStep step).old? = step.old? := by
  cases step with
  | gone => rfl
  | added => rfl
  | both a b => simp only [ofStep]; split <;> simp [old?, Step.old?, compareWords_old]

theorem ofStep_new (step : Step String) : (ofStep step).new? = step.new? := by
  cases step with
  | gone => rfl
  | added => rfl
  | both a b => simp only [ofStep]; split <;> simp_all [new?, Step.new?, compareWords_new]

end Row

/-- The words of a line that say something, as sorted hashes. -/
def vocabulary (line : String) : Array UInt64 :=
  (((words line).filter tells).map hash).mergeSort.toArray

/-- How many words two lines share, out of a hundred. -/
def likeness (a b : Array UInt64) : Nat := Id.run do
  let mut shared := 0
  let mut i := 0
  let mut j := 0
  while i < a.size && j < b.size do
    if a[i]! == b[j]! then
      shared := shared + 1
      i := i + 1
      j := j + 1
    else if a[i]! < b[j]! then i := i + 1
    else j := j + 1
  return 200 * shared / max 1 (a.size + b.size)

/-- How alike two lines have to be to count as two forms of one. -/
def leastLikeness : Nat := 45

/-- Pairs up lines that are two forms of one. Among very many, only lines in the same place are tried. -/
def similar (gone added : Array String) : Array (Nat × Nat) :=
  let a := gone.map vocabulary
  let b := added.map vocabulary
  let worth (i j : Nat) : Nat :=
    let likeness := likeness a[i]! b[j]!
    if likeness < leastLikeness then 0 else likeness
  if a.size * b.size ≤ 2500 then best a.size b.size worth
  else if a.size == b.size then
    (Array.range a.size).filterMap fun index => if worth index index = 0 then none else some (index, index)
  else #[]

/-- The rows so far, and the lines that went and came since the last one that is in both texts. -/
structure Rows where
  done : Array Row := #[]
  gone : Array String := #[]
  added : Array String := #[]

namespace Rows

def all (rows : Rows) : Array Row :=
  rows.done ++ (align rows.gone.toList rows.added.toList (skips (similar rows.gone rows.added))).map Row.ofStep

def step (rows : Rows) : Step String → Rows
  | .gone line => { rows with gone := rows.gone.push line }
  | .added line => { rows with added := rows.added.push line }
  | .both old new => { done := rows.all.push (Row.ofStep (.both old new)) }

def old (rows : Rows) : List String := rows.done.toList.filterMap Row.old? ++ rows.gone.toList

def new (rows : Rows) : List String := rows.done.toList.filterMap Row.new? ++ rows.added.toList

theorem all_old (rows : Rows) : rows.all.toList.filterMap Row.old? = rows.old := by
  have : Row.old? ∘ Row.ofStep = Step.old? := funext Row.ofStep_old
  simp [all, old, List.filterMap_map, this, align_old]

theorem all_new (rows : Rows) : rows.all.toList.filterMap Row.new? = rows.new := by
  have : Row.new? ∘ Row.ofStep = Step.new? := funext Row.ofStep_new
  simp [all, new, List.filterMap_map, this, align_new]

theorem step_old (rows : Rows) (step : Step String) :
    (rows.step step).old = rows.old ++ step.old?.toList := by
  cases step with
  | gone => simp [Rows.step, old, Step.old?]
  | added => simp [Rows.step, old, Step.old?]
  | both a b =>
    have := all_old rows
    simp only [old] at this
    simp [Rows.step, old, this, List.filterMap_append, Row.ofStep_old, Step.old?]

theorem step_new (rows : Rows) (step : Step String) :
    (rows.step step).new = rows.new ++ step.new?.toList := by
  cases step with
  | gone => simp [Rows.step, new, Step.new?]
  | added => simp [Rows.step, new, Step.new?]
  | both a b =>
    have := all_new rows
    simp only [new] at this
    simp [Rows.step, new, this, List.filterMap_append, Row.ofStep_new, Step.new?]

end Rows

/-- Compares two texts, given as lines. -/
def compareLines (old new : List String) : Array Row :=
  ((compare tells old new).foldl Rows.step {}).all

/-- The old text can be read off the comparison. -/
theorem compareLines_old (old new : List String) :
    (compareLines old new).toList.filterMap Row.old? = old := by
  have steps (steps : List (Step String)) (rows : Rows) :
      (steps.foldl Rows.step rows).old = rows.old ++ steps.filterMap Step.old? := by
    induction steps generalizing rows with
    | nil => simp
    | cons step steps ih =>
      cases picked : step.old? <;> simp [ih, Rows.step_old, picked]
  rw [compareLines, Rows.all_old, ← Array.foldl_toList, steps, compare, align_old]
  simp [Rows.old]

/-- And so can the new one. -/
theorem compareLines_new (old new : List String) :
    (compareLines old new).toList.filterMap Row.new? = new := by
  have steps (steps : List (Step String)) (rows : Rows) :
      (steps.foldl Rows.step rows).new = rows.new ++ steps.filterMap Step.new? := by
    induction steps generalizing rows with
    | nil => simp
    | cons step steps ih =>
      cases picked : step.new? <;> simp [ih, Rows.step_new, picked]
  rw [compareLines, Rows.all_new, ← Array.foldl_toList, steps, compare, align_new]
  simp [Rows.new]

/-! ### What is worth showing -/

/-- A part of the comparison as it is shown. -/
inductive Shown where
  | row (row : Row)
  /-- How many lines are left out because nothing changed near them. -/
  | skipped (count : Nat)
deriving BEq, Repr, Inhabited

/-- Keeps this many rows at the start and at the end, and leaves out what is between them. -/
def shorten (rows : Array Shown) (start stop : Nat) : Array Shown :=
  let count := rows.size - start - stop
  if count ≤ 1 then rows
  else (rows.extract 0 start).push (.skipped count) ++ rows.extract (rows.size - stop) rows.size

/-- The changes, with some lines around them. There is nothing to show if nothing changed. -/
def shown (rows : Array Row) (around : Nat := 2) : Array Shown := Id.run do
  let mut out := #[]
  let mut same := #[]
  for row in rows do
    if row matches .same _ then same := same.push (.row row)
    else
      out := (out ++ shorten same (if out.isEmpty then 0 else around) around).push (.row row)
      same := #[]
  return if out.isEmpty then #[] else out ++ shorten same around 0

end Diff

end Web
