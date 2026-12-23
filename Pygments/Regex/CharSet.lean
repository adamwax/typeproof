import Std.Data.HashMap

/-!
# Sets of characters

Nearly all characters in code are ASCII, so a set has a bit for each of those. Whether it has another one is only worked out
when that comes up. The tables for that are what the Python says that `extract.py` ran in.
-/

namespace Pygments

structure CharSet where
  /-- The first 64 characters of ASCII that are in the set, and the other 64. -/
  low : UInt64 := 0
  high : UInt64 := 0
  /-- Whether another character is in the set. -/
  others : Char → Bool := fun _ => false
  /-- Whether that is possible at all. -/
  hasOthers : Bool := false
deriving Inhabited

namespace CharSet

/-- Whether one of two halves of ASCII has the bit for a character. -/
@[inline] def hasBit (low high : UInt64) (c : UInt8) : Bool :=
  (if c < 64 then low else high) >>> (c &&& 63).toUInt64 &&& 1 != 0

def contains (set : CharSet) (c : Char) : Bool :=
  if c.val < 128 then hasBit set.low set.high c.val.toUInt8 else set.others c

def union (first second : CharSet) : CharSet where
  low := first.low ||| second.low
  high := first.high ||| second.high
  others := if !second.hasOthers then first.others else if !first.hasOthers then second.others else
    fun c => first.others c || second.others c
  hasOthers := first.hasOthers || second.hasOthers

def complement (set : CharSet) : CharSet where
  low := ~~~set.low
  high := ~~~set.high
  others := fun c => !set.others c
  hasOthers := true

/-! ## Ranges -/

/-- The first and the last character. -/
abbrev Range := Char × Char

/-- The bits from one place to another. -/
private def bits (first last : UInt32) : UInt64 :=
  if first > last then 0 else (0xFFFFFFFFFFFFFFFF >>> (63 - (last - first)).toUInt64) <<< first.toUInt64

/-- Where ranges start, and right after them where they end, in the order of the characters. Ranges that touch are one. -/
private def edges (ranges : Array Range) : Array UInt32 :=
  let isSorted := (List.range (ranges.size - 1)).all fun i => ranges[i]!.1 < ranges[i + 1]!.1
  let sorted := if isSorted then ranges else ranges.qsort (·.1 < ·.1)
  sorted.foldl (init := #[]) fun edges (first, last) =>
    match edges.back? with
    | some stop => if first.val <= stop then edges.pop.push (max stop (last.val + 1)) else edges.push first.val |>.push (last.val + 1)
    | none => #[first.val, last.val + 1]

/-- Whether an odd number of edges is not after a character. -/
private def isInside (edges : Array UInt32) (c : UInt32) : Bool := go 0 edges.size
where
  go (low high : Nat) : Bool :=
    if low < high then
      let middle := (low + high) / 2
      if edges[middle]! <= c then go (middle + 1) high else go low middle
    else low % 2 == 1
  termination_by high - low

def ofRanges (ranges : Array Range) : CharSet :=
  let beyond := ranges.filter (·.2.val >= 128)
  { low := ranges.foldl (init := 0) fun low (first, last) => low ||| bits first.val (min last.val 63)
    high := ranges.foldl (init := 0) fun high (first, last) =>
      if last.val < 64 then high else high ||| bits (max first.val 64 - 64) (min last.val 127 - 64)
    others := if beyond.isEmpty then fun _ => false else
      let edges := edges beyond
      fun c => isInside edges c.val
    hasOthers := !beyond.isEmpty }

def ofChar (c : Char) : CharSet := ofRanges #[(c, c)]

/-! ## Tables -/

/-- Reads characters, and ranges such as `a-z`. After a backslash, a character stands for itself. -/
private def readRanges (text : String) : Array Range := go text.toList #[]
where
  go : List Char → Array Range → Array Range
    | '\\' :: c :: rest, ranges => go rest (ranges.push (c, c))
    | first :: '-' :: last :: rest, ranges => go rest (ranges.push (first, last))
    | c :: rest, ranges => go rest (ranges.push (c, c))
    | [], ranges => ranges

private def classes : Thunk (Std.HashMap String (Thunk CharSet)) := .mk fun _ =>
  ((include_str "../Tables/unicode.txt").splitOn "\n").foldl (init := ∅) fun classes line =>
    match line.splitOn " " with
    | [] | [_] => classes
    | name :: ranges => classes.insert name (.mk fun _ => ofRanges (readRanges (" ".intercalate ranges)))

/-- A class of characters that Unicode or Python have a name for, such as `Lu`. -/
def named? (name : String) : Option CharSet := (classes.get[name]?).map (·.get)

/-- A class with these ranges of ASCII. The others are looked up when they are needed. -/
private def standard (name : String) (ascii : Array Range) : CharSet :=
  let set : Thunk CharSet := .mk fun _ => (named? name).getD {}
  { ofRanges ascii with others := fun c => set.get.others c, hasOthers := true }

/-- `\d` -/
def digit : CharSet := standard "digit" #[('0', '9')]

/-- `\s` -/
def space : CharSet := standard "space" #[('\t', '\r'), ('\x1c', ' ')]

/-- `\w` -/
def word : CharSet := standard "word" #[('0', '9'), ('A', 'Z'), ('_', '_'), ('a', 'z')]

/-! ## Case -/

private def caseGroups : Thunk (Std.HashMap Char (List Char)) := .mk fun _ =>
  ((include_str "../Tables/casing.txt").trimAscii.copy.splitOn " ").foldl (init := ∅) fun groups group =>
    group.foldl (init := groups) fun groups c => groups.insert c group.toList

/-- The characters beyond ASCII that are the same as one of its letters when case does not matter. -/
private def foreignLetters : List (Char × Char) := [('İ', 'i'), ('ı', 'i'), ('ſ', 's'), ('\u212a', 'k')]

/-- All characters that are the same when case does not matter. -/
def variants (c : Char) : List Char :=
  if c.val >= 128 then (caseGroups.get[c]?).getD [c]
  else if c.isAlpha then
    c.toLower :: c.toUpper :: foreignLetters.filterMap fun (other, letter) => if letter == c.toLower then some other else none
  else [c]

/-- The characters that are in a set if case does not matter. -/
def anyCase (set : CharSet) : CharSet :=
  let letters : UInt64 := 0x7FFFFFE
  let foreign := foreignLetters.filter fun (c, _) => set.hasOthers && set.others c
  let set := foreign.foldl (init := set) fun set (_, letter) => set.union (ofChar letter)
  { set with
    high := set.high ||| (set.high &&& letters) <<< 32 ||| set.high >>> 32 &&& letters
    others := fun c => (variants c).any set.contains
    hasOthers := set.hasOthers || set.high != 0 }

end CharSet

end Pygments
