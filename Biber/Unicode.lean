import Std.Data.HashMap

/-!
# Unicode's data

`lake exe biber-data` made the files in `Biber/Unicode`, which are read the first time that something needs them. Biber takes
the properties of characters from version 15.0 of Unicode. `COPYING` says where the notice for this data is.
-/

namespace Biber.Unicode

/-! ## Reading the files -/

private def digit? (c : UInt8) : Option UInt32 :=
  if c >= 48 && c <= 57 then some (c.toUInt32 - 48) else if c >= 65 && c <= 70 then some (c.toUInt32 - 55) else none

/-- Goes through the hexadecimal numbers in a part of a file. `step` gets the character before each number, which is a line
feed for the first one. Between two characters that are not digits, the number is 0. -/
@[specialize] partial def foldNumbers {σ : Type} (bytes : ByteArray) (start stop : Nat) (init : σ)
    (step : σ → Char → UInt32 → σ) : σ :=
  go start '\n' 0 init
where
  go (k : Nat) (mark : Char) (number : UInt32) (state : σ) : σ :=
    if k >= stop then step state mark number else
    let c := bytes.get! k
    match digit? c with
    | some digit => go (k + 1) mark (16 * number + digit) state
    | none => go (k + 1) (.ofNat c.toNat) 0 (step state mark number)

/-- Goes through all numbers in a file, which ends in a line feed. -/
@[inline] def foldFile {σ : Type} (file : String) (init : σ) (step : σ → Char → UInt32 → σ) : σ :=
  let bytes := file.toUTF8
  foldNumbers bytes 0 (bytes.size - 1) init step

/-- Where the numbers start in the line of a file that has a name in front of them, and where the line ends. -/
partial def findLine? (file name : ByteArray) (line : Nat := 0) : Option (Nat × Nat) :=
  if line >= file.size then none else
  let stop := lineEnd line
  if startsWithName 0 then some (line + name.size + 1, stop) else findLine? file name (stop + 1)
where
  lineEnd (k : Nat) : Nat := if file.get! k == 10 then k else lineEnd (k + 1)
  startsWithName (k : Nat) : Bool :=
    if k == name.size then file.get! (line + k) == 32 else file.get! (line + k) == name.get! k && startsWithName (k + 1)

end Unicode

/-! ## Sets of characters -/

/-- Ranges of characters in ascending order, with a gap between any two of them. -/
structure CharSet where
  ranges : Array (UInt32 × UInt32) := #[]
deriving Inhabited, BEq

namespace CharSet

/-- Whether a set has a character. -/
def contains (set : CharSet) (c : Char) : Bool :=
  go 0 set.ranges.size
where
  /-- Searches the ranges from `low` up to, but not including, `high`. -/
  go (low high : Nat) : Bool :=
    if low < high then
      let middle := (low + high) / 2
      let (first, last) := set.ranges[middle]!
      if c.val < first then go low middle
      else if c.val > last then go (middle + 1) high
      else true
    else false
  termination_by high - low

def ofRange (first last : Char) : CharSet :=
  if first <= last then { ranges := #[(first.val, last.val)] } else {}

/-- Puts ranges in order that may overlap. -/
def ofRanges (ranges : Array (UInt32 × UInt32)) : CharSet where
  ranges := (ranges.qsort (·.1 < ·.1)).foldl (init := #[]) fun result (first, last) =>
    match result.back? with
    | some (start, stop) => if first <= stop + 1 then result.pop.push (start, max stop last) else result.push (first, last)
    | none => #[(first, last)]

def union (a b : CharSet) : CharSet :=
  ofRanges (a.ranges ++ b.ranges)

/-- All characters that are not in a set. -/
def complement (set : CharSet) : CharSet := Id.run do
  let mut ranges := #[]
  let mut next : UInt32 := 0
  for (first, last) in set.ranges do
    if next < first then ranges := ranges.push (next, first - 1)
    next := last + 1
  return { ranges := if next <= 0x10FFFF then ranges.push (next, 0x10FFFF) else ranges }

end CharSet

namespace Unicode

/-! ## Properties -/

private def properties : ByteArray := (include_str "Unicode/properties.txt").toUTF8

/-- The characters of a general category with two letters, such as `Lu`, or of a script, such as `Han`. -/
private def listed? (name : String) : Option CharSet := do
  let (start, stop) ← findLine? properties name.toUTF8
  return { ranges := foldNumbers properties start stop #[] fun ranges mark number =>
    if mark == '-' then ranges.pop.push ((ranges.back?.getD (0, 0)).1, number) else ranges.push (number, number) }

/-- The general categories with two letters. Those without characters of their own are `Cs` and `Cn`. -/
private def categories : List String :=
  ["Lu", "Ll", "Lt", "Lm", "Lo", "Mn", "Mc", "Me", "Nd", "Nl", "No", "Pc", "Pd", "Ps", "Pe", "Pi", "Pf", "Po", "Sm", "Sc",
    "Sk", "So", "Zs", "Zl", "Zp", "Cc", "Cf", "Co", "Cs"]

/-- The characters of a general category, such as `Lu` or `L`, or of a script. -/
def property? (name : String) : Option CharSet :=
  let all (names : List String) : CharSet := .ofRanges ((names.filterMap listed?).toArray.flatMap (·.ranges))
  if name == "Cn" then some (all categories).complement
  else if name == "C" then some (all (categories.filter (!·.startsWith "C"))).complement
  else if name == "LC" then some (all ["Lu", "Ll", "Lt"])
  else if name.length == 1 then
    match categories.filter (·.startsWith name) with
    | [] => none
    | names => some (all names)
  else listed? name

private def letters : Thunk CharSet := Thunk.mk fun _ => (property? "L").getD {}

def isLetter (c : Char) : Bool := c.isAlpha || c.val >= 0x80 && letters.get.contains c

def marks : Thunk CharSet := Thunk.mk fun _ => (property? "M").getD {}

/-- What belongs to the character before it for a reader. This is from version 8.0 of Unicode. -/
def extending : Thunk CharSet := Thunk.mk fun _ => ((property? "Extend").getD {}).union ((property? "SpacingMark").getD {})

def dashes : Thunk CharSet := Thunk.mk fun _ => (property? "Dash").getD {}

/-! ## White space

Texts from web pages often have other spaces than the usual one. -/

/-- White space, which is what `\s` stands for in Perl. -/
def spaces : Thunk CharSet := Thunk.mk fun _ =>
  ((property? "Zs").getD {}).union (.ofRanges #[(0x09, 0x0D), (0x85, 0x85), (0x2028, 0x2029)])

def isSpace (c : Char) : Bool :=
  if c.val < 0x80 then c == ' ' || '\t' ≤ c && c ≤ '\r' else spaces.get.contains c

/-- A text without the white space at its ends. -/
def trim (text : String) : String := ((text.dropWhile isSpace).dropEndWhile isSpace).copy

/-- Writes one space for all white space between two words, and none at the ends. -/
def withSingleSpaces (text : String) : String :=
  let text := text.foldl (init := "") fun result c =>
    if !isSpace c then result.push c
    else if result.isEmpty || result.endsWith " " then result else result.push ' '
  text.trimAsciiEnd.copy

/-! ## Normalization -/

private def classes : Thunk (Std.HashMap UInt32 UInt8) := Thunk.mk fun _ =>
  let add (table : Std.HashMap UInt32 UInt8) (first last : UInt32) (number : UInt8) :=
    (last - first + 1).toNat.fold (init := table) fun k _ table => table.insert (first + k.toUInt32) number
  (foldFile (include_str "Unicode/combining.txt") ({}, 0, 0) fun (table, number, last) mark code =>
    if mark == '\n' then (table, code.toUInt8, 0)
    else if mark == '-' then (add table (last + 1) code number, number, code)
    else (table.insert code number, number, code)).1

/-- The canonical combining class of a character. It is 0 for most of them, which start something new. -/
def combiningClass (c : Char) : UInt8 :=
  if c.val < 0x300 then 0 else classes.get.getD c.val 0

/-- What a character is equivalent to. -/
private structure Decomposition where
  first : Char
  second? : Option Char := none

private structure Normalization where
  decompositions : Std.HashMap Char Decomposition := {}
  compositions : Std.HashMap (Char × Char) Char := {}

private def normalization : Thunk Normalization := Thunk.mk fun _ =>
  /- The line so far: the character, whether it can be put together again, and what follows it. -/
  let finish (tables : Normalization) : Char × Bool × List Char → Normalization
    | (c, isComposed, [second, first]) => {
        decompositions := tables.decompositions.insert c { first, second? := some second }
        compositions := if isComposed then tables.compositions.insert (first, second) c else tables.compositions }
    | (c, _, [first]) => { tables with decompositions := tables.decompositions.insert c { first } }
    | _ => tables
  let (tables, line) := foldFile (include_str "Unicode/decompositions.txt") ({}, 'A', true, []) fun (tables, line) mark code =>
    let c := Char.ofNat code.toNat
    if mark == '\n' then (finish tables line, c, true, [])
    else (tables, line.1, line.2.1 && mark != '=', c :: line.2.2)
  finish tables line

/-- The first syllable of Korean, and how many there are. A syllable is made of a consonant, a vowel, and maybe another
consonant, and their numbers give its own. -/
private def firstSyllable : Nat := 0xAC00
private def syllableCount : Nat := 11172

/-- Adds a character to a text, taken apart as far as possible. -/
private partial def decompose (text : Array Char) (c : Char) : Array Char :=
  if c.val < 0xC0 then text.push c else
  let number := c.toNat - firstSyllable
  if c.toNat >= firstSyllable && number < syllableCount then
    let text := text ++ #[Char.ofNat (0x1100 + number / 588), Char.ofNat (0x1161 + number % 588 / 28)]
    if number % 28 == 0 then text else text.push (.ofNat (0x11A7 + number % 28))
  else match normalization.get.decompositions[c]? with
    | some { first, second? } => second?.toArray.foldl decompose (decompose text first)
    | none => text.push c

/-- Puts the last character of a text where it belongs among the marks before it. -/
private partial def settle (text : Array Char) (k : Nat) : Array Char :=
  if k == 0 then text else
  let order := combiningClass text[k]!
  if order != 0 && combiningClass text[k - 1]! > order then settle (text.swapIfInBounds (k - 1) k) (k - 1) else text

private def isAscii (text : String) : Bool :=
  text.utf8ByteSize == text.length

private def decomposed (text : String) : Array Char :=
  text.foldl (init := #[]) fun result c =>
    let start := result.size
    let result := decompose result c
    (result.size - start).fold (init := result) fun k _ result => settle result (start + k)

/-- Normalization Form D: characters with accents become letters and marks. -/
def nfd (text : String) : String :=
  if isAscii text then text else .ofList (decomposed text).toList

private def compose? (a b : Char) : Option Char :=
  let vowel := b.toNat - 0x1161
  let final := b.toNat - 0x11A7
  let syllable := a.toNat - firstSyllable
  if a.val >= 0x1100 && a.val < 0x1113 && b.val >= 0x1161 && vowel < 21 then
    some (.ofNat (firstSyllable + ((a.toNat - 0x1100) * 21 + vowel) * 28))
  else if a.toNat >= firstSyllable && syllable < syllableCount && syllable % 28 == 0 && b.val > 0x11A7 && final < 28 then
    some (.ofNat (a.toNat + final))
  else normalization.get.compositions[(a, b)]?

/-- Normalization Form C: letters and marks become characters with accents where there are any. -/
def nfc (text : String) : String := Id.run do
  if isAscii text then return text
  let mut result := #[]
  /- Where the last character is that marks can join, and the class of the mark after it that was added last. -/
  let mut starter? : Option Nat := none
  let mut lastClass : UInt8 := 0
  for c in decomposed text do
    let order := combiningClass c
    if let some starter := starter? then
      if result.size == starter + 1 || lastClass < order then
        if let some joined := compose? result[starter]! c then
          result := result.set! starter joined
          continue
    if order == 0 then starter? := some result.size
    lastClass := order
    result := result.push c
  return .ofList result.toList

/-! ## Upper and lower case -/

/-- What a case makes of some characters. Those that become more than one are in `special`. -/
private structure CaseTable where
  /-- The first and last character of a range, the distance between two of its characters, and what the first one becomes. -/
  runs : Array (UInt32 × UInt32 × UInt32 × UInt32) := #[]
  special : Std.HashMap Char String := {}

private structure CaseTables where
  lower : CaseTable := {}
  title : CaseTable := {}
  upper : CaseTable := {}

private def caseTables : Thunk CaseTables := Thunk.mk fun _ =>
  let add (first last step : UInt32) (targets : List UInt32) (table : CaseTable) : CaseTable :=
    match targets with
    | [target] => { table with runs := table.runs.push (first, last, step, target) }
    | _ =>
      let text := String.ofList (targets.reverse.map fun code => .ofNat code.toNat)
      { table with special := table.special.insert (.ofNat first.toNat) text }
  let finish (tables : CaseTables) : Char × List UInt32 × UInt32 × UInt32 → CaseTables
    | (_, [], _) => tables
    | (case, numbers, last, step) =>
      let first := numbers.getLast?.getD 0
      let add := add first (if last == 0 then first else last) step numbers.dropLast
      match case with
      | 'l' => { tables with lower := add tables.lower }
      | 't' => { tables with title := add tables.title }
      | _ => { tables with upper := add tables.upper }
  let (tables, line) := foldFile (include_str "Unicode/cases.txt") ({}, 'l', [], 0, 1) fun (tables, line) mark number =>
    let (case, numbers, last, step) := line
    match mark with
    | '\n' => (finish tables line, 'l', [], 0, 1)
    | ' ' => (tables, case, number :: numbers, last, step)
    | '-' => (tables, case, numbers, number, 1)
    | '/' => (tables, case, numbers, number, 2)
    | case => (tables, case, [], 0, 1)
  finish tables line

/-- What a character becomes if it is a single one. The runs are in ascending order and do not overlap. -/
private def CaseTable.letter? (table : CaseTable) (c : Char) : Option Char :=
  go 0 table.runs.size
where
  /-- Searches the runs from `low` up to, but not including, `high`. -/
  go (low high : Nat) : Option Char :=
    if low < high then
      let middle := (low + high) / 2
      let (first, last, step, target) := table.runs[middle]!
      if c.val < first then go low middle
      else if c.val > last then go (middle + 1) high
      else if (c.val - first) % step == 0 then some (.ofNat (target + (c.val - first)).toNat)
      else none
    else none
  termination_by high - low

private def CaseTable.convert? (table : CaseTable) (c : Char) : Option String :=
  match table.special[c]? with
  | some text => some text
  | none => (table.letter? c).map String.singleton

/-- The small form of a letter, or the character itself if it has none or more than one character would be needed. -/
def lowerLetter (c : Char) : Char :=
  if c.val < 0x80 then c.toLower else (caseTables.get.lower.letter? c).getD c

/-- The capital form of a letter, or the character itself if it has none or more than one character would be needed. -/
def upperLetter (c : Char) : Char :=
  if c.val < 0x80 then c.toUpper else (caseTables.get.upper.letter? c).getD c

def lower (c : Char) : String :=
  if c.val < 0x80 then .singleton c.toLower else (caseTables.get.lower.convert? c).getD (.singleton c)

def upper (c : Char) : String :=
  if c.val < 0x80 then .singleton c.toUpper else (caseTables.get.upper.convert? c).getD (.singleton c)

/-- The form of a character at the start of a word whose other letters are small. -/
def title (c : Char) : String :=
  if c.val < 0x80 then .singleton c.toUpper else (caseTables.get.title.convert? c).getD (upper c)

def lowerCase (text : String) : String :=
  text.foldl (init := "") fun result c => result ++ lower c

def upperCase (text : String) : String :=
  text.foldl (init := "") fun result c => result ++ upper c

end Biber.Unicode
