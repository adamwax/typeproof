import Pdf.Spelling

/-!
The order in which people read what stands on a line. Hebrew and Arabic are read from the right, but the numbers and foreign words among
them from the left. A PDF only tells where each character is, and sometimes several texts would look the same there. This finds the most
likely one. It turns around what Unicode's bidirectional algorithm (Unicode Standard Annex #9) does.
-/

namespace Web.Reading

open Font.OpenType (Bidi.classOf Bidi.Run Bidi.order mirror?)
open Pdf.Spelling (isFromRight)

/-- How a part of a line is read. -/
inductive Way where
  | fromLeft
  | fromRight
  /-- From the left, as all numbers are, but within text that is read from the right. -/
  | number
  /-- As what is around it. -/
  | open_
deriving BEq, Inhabited

/-- The opening brackets, each with the one that closes it. -/
def brackets : List (Char × Char) := [('(', ')'), ('[', ']'), ('{', '}'), ('⟨', '⟩'), ('«', '»'), ('‹', '›')]

/-- Signs that are written before or after a word without a space between them. -/
def isStop (c : Char) : Bool := ".,:;!?،؛؟۔".contains c

/-- Signs of formulas, which are read from the left in all languages. -/
def isOperator (c : Char) : Bool := "=+−×÷·*/<>≤≥≠≈±^".contains c

def isHyphen (c : Char) : Bool := c == '-' || c == '‐' || c == '‑'

/-- Signs that are written after a number. -/
def isPercent (c : Char) : Bool := "%‰٪؉".contains c

def isDigit (c : Char) : Bool := match Bidi.classOf c.val with
  | .en | .an => true
  | _ => false

/-- What stands on a line, or in one cell of a table, from left to right. -/
structure Row where
  letters : Array Char
  /-- For each character, whether the word that it touches goes on to its left and to its right. -/
  sides : Array (Bool × Bool)

namespace Row

def of (letters : Array Char) : Row :=
  let isWordly (c : Char) : Bool := c.isAlphanum || c.toNat ≥ 0xc0 && match Bidi.classOf c.val with
    | .l | .r | .al | .en | .an | .nsm => true
    | _ => false
  /- Whether there is a letter before each character, back to the last space. -/
  let after (letters : List Char) : List Bool :=
    (letters.foldl (init := ([], false)) fun (found, isAfter) c =>
      (isAfter :: found, if c.isWhitespace then false else isAfter || isWordly c)).1
  { letters, sides := ((after letters.toList).reverse.zip (after letters.toList.reverse)).toArray }

/-- How the sign at an index tells that the text around it is read, by the side on which it touches a word. -/
def wayOfStop (row : Row) (index : Nat) : Way :=
  match row.sides.getD index default with
  | (true, false) => .fromLeft
  | (false, true) => .fromRight
  | _ => .open_

/-- Whether the bracket at an index opens towards the word that it touches, if it is a bracket and touches one. -/
def isTowards? (row : Row) (index : Nat) : Option Bool := do
  let c ← row.letters[index]?
  let isOpening := brackets.any (·.1 == c)
  guard (isOpening || brackets.any (·.2 == c))
  match row.sides.getD index default with
    | (true, false) => some !isOpening
    | (false, true) => some isOpening
    | _ => none

/-- How many more brackets look as they do on the page than as they are read, beside words that are read from the right, and beside others
on lines that have such words. In some PDFs brackets have the characters that somebody typed. -/
def shownBrackets (row : Row) : Int × Int :=
  let { letters, .. } := row
  if !letters.any isFromRight then (0, 0)
  else letters.size.fold (init := (0, 0)) fun index _ (own, others) =>
    let change := match row.isTowards? index with
      | some true => 1
      | some false => -1
      | none => 0
    if index > 0 && letters[index - 1]?.any isFromRight || letters[index + 1]?.any isFromRight then (own + change, others)
    else (own, others + change)

/-- What speaks for reading a row from the right and from the left: letters in words, and which side of a word its stops are on. A stop
among words that are all read in the same way says nothing about the others. -/
def evidence (row : Row) : Nat × Nat × Int :=
  let { letters, .. } := row
  let isFromLeft (c : Char) : Bool := Bidi.classOf c.val == .l
  let last (letters : List Char) : List Way := letters.scanl (init := .open_) fun way c =>
    if isFromRight c then .fromRight else if isFromLeft c then .fromLeft else way
  let isAlike := ((last letters.toList).zip ((last letters.toList.reverse).reverse.drop 1)).toArray.map fun (before, after) =>
    before != .open_ && before == after
  letters.size.fold (init := (0, 0, 0)) fun index _ (right, left, stops) =>
    let c := letters[index]
    let isInWord (test : Char → Bool) : Bool := test c && (index > 0 && letters[index - 1]?.any test || letters[index + 1]?.any test)
    let stops := if !isStop c || isAlike.getD index false then stops else match row.wayOfStop index with
      | .fromRight => stops + 1
      | .fromLeft => stops - 1
      | _ => stops
    (if isInWord isFromRight && !Pdf.Spelling.isSign c then right + 1 else right, if isInWord isFromLeft then left + 1 else left, stops)

/-- Parts of a row that are read in the same way, each with where it starts and stops. -/
def parts (ways : Array Way) : Array (Way × Nat × Nat) :=
  ways.size.fold (init := #[]) fun index _ parts =>
    match parts.back? with
    | some (way, start, _) =>
      if way == ways[index] then parts.pop.push (way, start, index + 1) else parts.push (ways[index], index, index + 1)
    | none => #[(ways[index], index, index + 1)]

def fill (ways : Array Way) (way : Way) (start stop : Nat) : Array Way :=
  (stop - start).fold (init := ways) fun offset _ ways => ways.set! (start + offset) way

/-- Whether what is on both sides of a hyphen or a dash is read from the left with it. That is so for a date or another number in several
parts. What is from one number to another mostly starts with the smaller one, and Unicode's algorithm turns it around after Arabic letters. -/
def isRange (row : Row) (index : Nat) : Bool :=
  let isPart (c : Char) : Bool := isDigit c || isHyphen c
  let before := (row.letters.toList.take index).reverse.takeWhile isPart
  let after := (row.letters.toList.drop (index + 1)).takeWhile isPart
  let number (digits : List Char) : Nat := digits.foldl (init := 0) fun number digit => 10 * number + digit.toNat % 16
  before.any isHyphen || after.any isHyphen || number before.reverse ≤ number after

/-- What letters, numbers and stops say about their places. -/
def known (row : Row) (areShown : Bool) : Array Way := Id.run do
  let { letters, sides } := row
  let kinds := letters.map fun c => Bidi.classOf c.val
  let isArabic := kinds.contains .al
  let mut ways := letters.mapIdx fun index c =>
    if isFromRight c then .fromRight
    else if isStop c then row.wayOfStop index
    else match kinds[index]! with
      | .l => .fromLeft
      | .en | .an => .number
      -- A foreign word at the end of the line can have a hyphen because it goes on in the next one.
      | _ => if isHyphen c && sides[index]! == (true, false) && kinds[index - 1]! == .l && !(letters.extract 0 index).any isFromRight then .fromLeft
        else .open_
  let isNumber (ways : Array Way) (index : Nat) : Bool := ways[index]? == some .number
  for index in [0:letters.size] do
    if index > 0 && isNumber ways (index - 1) && letters[index + 1]?.any isDigit then
      let isSeparator := kinds[index]! == .cs || kinds[index]! == .es && !isArabic
      if isSeparator || (isHyphen letters[index]! || "‒–".contains letters[index]!) && row.isRange index then
        ways := ways.set! index .number
    -- Brackets as they are read look away from words that are read from the right.
    if !areShown then
      if let some isTowards := row.isTowards? index then ways := ways.set! index (if isTowards then .fromLeft else .fromRight)
  -- Signs such as those for money and percent belong to the number that they touch.
  for index in [1:letters.size] do
    if kinds[index]! == .et && isNumber ways (index - 1) && kinds[index - 1]! != .an then ways := ways.set! index .number
  for index in (List.range (letters.size - 1)).reverse do
    let isSign := kinds[index]! == .et && kinds[index + 1]! != .an && !(isArabic && isPercent letters[index]!) ||
      "+−±".contains letters[index]! && !(sides.getD index default).1
    if isSign && isNumber ways (index + 1) then ways := ways.set! index .number
  return ways

/-- Finds out how numbers are read. They belong to words and formulas that are read from the left if they are next to those. -/
def settleNumbers (row : Row) (ways : Array Way) (base : Way) : Array Way := Id.run do
  let { letters, .. } := row
  let mut ways := ways
  -- What is between two numbers of a formula belongs to it.
  for (way, start, stop) in parts ways do
    if way == .open_ && start > 0 && ways[start - 1]! == .number && ways[stop]? == some .number && (letters.extract start stop).any isOperator then
      ways := fill ways .number start stop
  -- One number can join another that has joined a word on either side.
  for isBackwards in [false, true] do
    for (way, start, stop) in if isBackwards then (parts ways).reverse else parts ways do
      if way == .number then
        let isOpen (index : Nat) : Bool := ways[index]! == .open_
        let left := start - ((List.range start).reverse.takeWhile isOpen).length
        let right := stop + ((List.range' stop (letters.size - stop)).takeWhile isOpen).length
        let joins (neighbour? : Option Way) (digit : Char) (between : Array Char) : Bool :=
          neighbour?.getD base == .fromLeft && !startsAnew between &&
            -- Digits of a script that is read from the right only join formulas.
            (digit.toNat < 0x80 || between.any isOperator || !between.any (·.isWhitespace))
        if joins (if left == 0 then none else ways[left - 1]?) letters[start]! (letters.extract left start) ||
            joins ways[right]? letters[stop - 1]! (letters.extract stop right) then
          ways := fill ways .fromLeft start stop
  return ways
where
  /-- Whether brackets end and others start in a part of a line, so that both belong to what is around it. -/
  startsAnew (part : Array Char) : Bool :=
    (part.toList.dropWhile fun c => !brackets.any (·.2 == c)).any fun c => brackets.any (·.1 == c)

/-- Gives everything else the way of what is on both sides, or else that of the row. -/
def settleOthers (ways : Array Way) (base : Way) : Array Way :=
  (parts ways).foldl (init := ways) fun ways (way, start, stop) =>
    if way != .open_ then ways
    else
      let side (way? : Option Way) : Way := match way?.getD base with
        | .number => .fromRight
        | way => way
      let (before, after) := (side (if start == 0 then none else ways[start - 1]?), side ways[stop]?)
      fill ways (if before == after then before else base) start stop

/-- Lets a part that is read the other way than its row have the brackets at its ends whose partners are in it. -/
def settleBrackets (row : Row) (open_ ways : Array Way) (base : Way) : Array Way :=
  (parts ways).foldl (init := ways) fun ways (way, start, stop) =>
    if way == base then ways
    else
      let (closings, openings) := (row.letters.extract start stop).foldl (init := (([] : List Char), ([] : List Char))) fun (closings, openings) c =>
        match brackets.lookup c, brackets.find? (·.2 == c), openings with
        | some closing, _, _ => (closings, closing :: openings)
        | _, some _, expected :: rest => if expected == c then (closings, rest) else (closings, openings)
        | _, some (opening, _), [] => (opening :: closings, openings)
        | _, none, _ => (closings, openings)
      let reach (wanted : List Char) (indices : List Nat) : Nat :=
        /- How many of these characters come up to the last partner. -/
        let isFree (index : Nat) : Bool := open_[index]? == some .open_
        ((indices.takeWhile isFree).foldl (init := (wanted, 0, 0)) fun (wanted, count, last) index =>
          if wanted.head? == row.letters[index]? then (wanted.tail, count + 1, count + 1) else (wanted, count + 1, last)).2.2
      let right := if openings.isEmpty then 0 else reach openings (List.range' stop (row.letters.size - stop))
      let left := if closings.isEmpty then 0 else reach closings.reverse (List.range start).reverse
      fill ways way (start - left) (stop + right)

/-- The level of each character. Even ones are read from the left, and odd ones from the right. -/
def levels (row : Row) (isFromRight areShown : Bool) : Array Nat :=
  let base : Way := if isFromRight then .fromRight else .fromLeft
  let known := row.settleNumbers (row.known areShown) base
  let ways := settleOthers known base
  (if areShown then row.settleBrackets known ways base else ways).map fun
    | .fromLeft => if isFromRight then 2 else 0
    | .number => 2
    | _ => 1

end Row

/-- The parts of a line in the order in which they are read. Cells of a table, with tabs between them, are read one by one. -/
def order (letters : Array Char) (isFromRight areShown : Bool) : Array Bidi.Run :=
  let tab := if isFromRight then 1 else 0
  let cells := (letters.toList.splitOn '\t').map fun cell => ((Row.of cell.toArray).levels isFromRight areShown).toList
  Bidi.order (List.intercalate [tab] cells).toArray

/-- How a character looks that stands for the same as this one where text is read from the right. -/
def turned (c : Char) : Char := ((mirror? c.val).map fun other => .ofNat other.toNat).getD c

end Web.Reading
