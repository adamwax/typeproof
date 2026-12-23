import Biber.Unicode

/-!
# Order of texts

Entries are sorted by the Unicode Collation Algorithm (UTS #10). Its default table is `Biber/Unicode/collation.txt`, what
languages change in it is in `orders.txt`, and `ideographs` has the orders of Chinese characters. `lake exe biber-data` makes
all of them, from version 13.0 of Unicode's table and from the rules of CLDR.
-/

namespace Biber

/-! ## Weights -/

/-- What an element of a text counts for: which letter it is, which accent it has, and its case. -/
structure Weights where
  primary : UInt16
  secondary : UInt16 := 0x20
  tertiary : UInt16 := 2
deriving Inhabited, BEq

namespace Collation

/-- Characters with the same weights, or with primary weights that increase like the characters. -/
private structure Run where
  first : UInt32
  last : UInt32
  isIncreasing : Bool
  weights : Array Weights
deriving Inhabited

/-- The weights of some characters and of those that belong together. -/
structure Entries where
  weights : Std.HashMap String (Array Weights) := {}
  /-- How long the entries can be that start with a character. -/
  lengths : Std.HashMap Char Nat := {}

private def Entries.add (entries : Entries) (codes : Array UInt32) (weights : Array Weights) : Entries :=
  match codes.toList.map fun code => Char.ofNat code.toNat with
  | [] => entries
  | first :: rest => {
      weights := entries.weights.insert (.ofList (first :: rest)) weights
      lengths := entries.lengths.insert first (max (rest.length + 1) (entries.lengths.getD first 1)) }

private structure Table where
  runs : Array Run := #[]
  contractions : Entries := {}

/-- Adds the number after a mark to the weights in a line. Those of an element are written like `1FA2.25:8`. -/
private def addWeight (weights : Array Weights) (mark : Char) (number : UInt32) : Array Weights :=
  match mark with
  | ' ' => weights.push { primary := number.toUInt16 }
  | '.' => weights.modify (weights.size - 1) ({ · with secondary := number.toUInt16 })
  | _ => weights.modify (weights.size - 1) ({ · with tertiary := number.toUInt16 })

private def table : Thunk Table := Thunk.mk fun _ =>
  /- The line so far: its characters, whether they are a range, and what sort of range that is. -/
  let finish (table : Table) : Array UInt32 × Char × Array Weights → Table
    | (codes, mark, weights) =>
      if mark == '+' then { table with contractions := table.contractions.add codes weights }
      else if codes.isEmpty then table
      else { table with runs := table.runs.push { first := codes[0]!, last := codes.back!, isIncreasing := mark == '-', weights } }
  let (table, line) := Unicode.foldFile (include_str "Unicode/collation.txt") ({}, #[], ' ', #[]) fun (table, line) mark number =>
    let (codes, kind, weights) := line
    match mark with
    | '\n' => (finish table line, #[number], ' ', #[])
    | '-' | '=' | '+' => (table, codes.push number, mark, weights)
    | _ => (table, codes, kind, addWeight weights mark number)
  finish table line

/-- The weights of a character that the table does not have, such as those of Chinese. -/
private def implicit (c : Char) : Array Weights :=
  let code := c.val
  let within (ranges : List (UInt32 × UInt32)) : Bool := ranges.any fun (first, last) => first <= code && code <= last
  let pair (base rest : UInt32) : Array Weights :=
    #[{ primary := base.toUInt16 }, { primary := (rest ||| 0x8000).toUInt16, secondary := 0, tertiary := 0 }]
  if within [(0x17000, 0x187F7), (0x18800, 0x18AFF), (0x18D00, 0x18D08)] then pair 0xFB00 (code - 0x17000)
  else if within [(0x1B170, 0x1B2FB)] then pair 0xFB01 (code - 0x1B170)
  else if within [(0x18B00, 0x18CD5)] then pair 0xFB02 (code - 0x18B00)
  else
    let base : UInt32 :=
      if within [(0x4E00, 0x9FFC), (0xFA0E, 0xFA0F), (0xFA11, 0xFA11), (0xFA13, 0xFA14), (0xFA1F, 0xFA1F), (0xFA21, 0xFA21),
        (0xFA23, 0xFA24), (0xFA27, 0xFA29)] then 0xFB40
      else if within [(0x3400, 0x4DBF), (0x20000, 0x2A6DD), (0x2A700, 0x2B734), (0x2B740, 0x2B81D), (0x2B820, 0x2CEA1),
        (0x2CEB0, 0x2EBE0), (0x30000, 0x3134A)] then 0xFB80
      else 0xFBC0
    pair (base + (code >>> 15)) (code &&& 0x7FFF)

/-- The weights of a character on its own. -/
private def weightsOf (c : Char) : Array Weights :=
  go 0 table.get.runs.size
where
  /-- Searches the runs from `low` up to, but not including, `high`. -/
  go (low high : Nat) : Array Weights :=
    if low < high then
      let middle := (low + high) / 2
      let run := table.get.runs[middle]!
      if c.val < run.first then go low middle
      else if c.val > run.last then go (middle + 1) high
      else if run.isIncreasing then run.weights.map fun weights =>
        { weights with primary := weights.primary + (c.val - run.first).toUInt16 }
      else run.weights
    else implicit c
  termination_by high - low

/-! ## Languages -/

/-- The order that a language gives ideographs. -/
structure Ideographs where
  weights : Std.HashMap Char (Array Weights) := {}
  /-- Whether signs such as `㈱` have the places of the ideographs in them. -/
  hasSigns : Bool := false

/-- What the order of a language changes in the default one. -/
structure Tailoring where
  entries : Entries := {}
  ideographs : Ideographs := {}
  /-- Whether accents count from the end of a text, as in the French of Canada. -/
  isBackwards : Bool := false
  /-- Whether Hiragana comes before Katakana where texts are the same otherwise. -/
  hiraganaFirst : Bool := false

/-- Numbers the characters of a list. Each new line counts as one more, because CLDR has a heading there. -/
private def ranked (list : String) (hasSigns : Bool := false) : Ideographs where
  weights := (list.foldl (init := ({}, 0x8000)) fun (weights, place) c =>
    (if c == '\n' then weights else weights.insert c #[{ primary := place }], place + 1)).1
  hasSigns

/-- Reads the list of Korean, in which ideographs count as the syllable at the start of their line, with accents. -/
private def syllabic (list : String) : Ideographs where
  weights := (list.splitOn "\n").foldl (init := {}) fun weights line =>
    let syllable := (Unicode.nfd (line.take 1).copy).toList.toArray.flatMap weightsOf
    ((line.drop 1).foldl (init := (weights, 0x21)) fun (weights, accent) c =>
      (weights.insert c (syllable.modify (syllable.size - 1) ({ · with secondary := accent })), accent + 1)).1

private def ideographs? (name : String) : Option Ideographs :=
  match name with
  | "zh__pinyin" => some (ranked (include_str "Unicode/ideographs/pinyin.txt") (hasSigns := true))
  | "zh__stroke" => some (ranked (include_str "Unicode/ideographs/stroke.txt") (hasSigns := true))
  | "zh__zhuyin" => some (ranked (include_str "Unicode/ideographs/zhuyin.txt") (hasSigns := true))
  | "zh__gb2312han" => some (ranked (include_str "Unicode/ideographs/gb2312.txt"))
  | "zh__big5han" => some (ranked (include_str "Unicode/ideographs/big5.txt"))
  | "ja" => some (ranked (include_str "Unicode/ideographs/japanese.txt"))
  | "ko" => some (syllabic (include_str "Unicode/ideographs/korean.txt"))
  | _ => none

private def orders : ByteArray := (include_str "Unicode/orders.txt").toUTF8

private def order? (name : String) : Option Tailoring := do
  let (start, stop) ← Unicode.findLine? orders name.toUTF8
  let (tailoring, codes, weights) := Unicode.foldNumbers orders start stop (({} : Tailoring), #[], #[])
    fun (tailoring, codes, weights) mark number =>
      match mark with
      | '\n' | '<' | '>' | ';' =>
        let isBackwards := tailoring.isBackwards || mark == '<'
        let hiraganaFirst := tailoring.hiraganaFirst || mark == '>'
        ({ entries := tailoring.entries.add codes weights, isBackwards, hiraganaFirst }, if number == 0 then #[] else #[number], #[])
      | '+' => (tailoring, codes.push number, weights)
      | _ => (tailoring, codes, addWeight weights mark number)
  return { tailoring with entries := tailoring.entries.add codes weights }

/-- What the first of some orders changes that exists. The names are like `cs`, `de__phonebook`, or `zh__pinyin`. -/
def tailoring? (names : List String) : Option Tailoring :=
  match names.findSome? order?, names.findSome? ideographs? with
  | none, none => none
  | order?, ideographs? => some { order?.getD {} with ideographs := ideographs?.getD {} }

end Collation

/-! ## Keys -/

/-- A way to put texts in order. -/
structure Collator where
  tailoring : Collation.Tailoring := {}
  /-- Whether capital letters come before small ones. -/
  upperFirst : Bool := true
  /-- Whether the case of letters counts at all. -/
  isCaseSensitive : Bool := true

namespace Collator

open Collation

private def isMark (c : Char) : Bool := Unicode.combiningClass c != 0

/-- The weights of a character that does not start a group. In the default table, those of an ideograph are two numbers that
make up its code, and signs such as `㈱` contain them. -/
private def weightsOf (collator : Collator) (c : Char) : Array Weights :=
  let { weights, hasSigns } := collator.tailoring.ideographs
  if let some weights := weights[c]? then weights
  else if !hasSigns then Collation.weightsOf c
  else (Collation.weightsOf c).foldl (init := #[]) fun result element =>
    let first := (result.back?.map (·.primary)).getD 0
    let ideograph := Char.ofNat (((first &&& 0x3F).toNat <<< 15) + (element.primary &&& 0x7FFF).toNat)
    if first < 0xFB40 || element.primary < 0x8000 then result.push element
    else match weights[ideograph]? with
      | some #[{ primary, .. }] => result.modify (result.size - 1) ({ · with primary })
      | _ => result.push element

/-- The weights of characters that belong together, and of others if the language gives them some of its own. -/
private def entry? (collator : Collator) (text : String) : Option (Array Weights) :=
  collator.tailoring.entries.weights[text]? <|> table.get.contractions.weights[text]?

/-- Extends what was read of a text by marks that belong to it although others stand between them. Returns the rest of the
text without them. -/
private partial def addMarks (collator : Collator) (known : String) (rest skipped : List Char) (lastClass : UInt8) :
    String × List Char :=
  match rest with
  | c :: rest' =>
    let order := Unicode.combiningClass c
    if order == 0 then (known, skipped.reverse ++ rest)
    else if order != lastClass && (collator.entry? (known.push c)).isSome then
      addMarks collator (known.push c) rest' skipped lastClass
    else addMarks collator known rest' (c :: skipped) order
  | [] => (known, skipped.reverse)

/-- The weights of the first element of a text, and what is left of the text. -/
private def next (collator : Collator) (c : Char) (rest : List Char) : Array Weights × List Char :=
  match collator.tailoring.entries.lengths[c]?, table.get.contractions.lengths[c]? with
  | none, none => (collator.weightsOf c, rest)
  | own?, default? =>
    let rec longest (length : Nat) : String × List Char :=
      match length with
      | 0 => (.singleton c, rest)
      | length + 1 =>
        let known := .singleton c ++ .ofList (rest.take (length + 1))
        if (collator.entry? known).isSome then (known, rest.drop (length + 1)) else longest length
    let (known, rest) := longest (max (own?.getD 1) (default?.getD 1) - 1)
    let (known, rest) := collator.addMarks known rest [] 0
    ((collator.entry? known).getD (collator.weightsOf c), rest)

/-- The weights of the elements of a text in Normalization Form D. -/
private def weights (collator : Collator) (text : String) : Array Weights :=
  go text.toList #[] text.length
where
  go (rest : List Char) (result : Array Weights) (fuel : Nat) : Array Weights :=
    match fuel, rest with
    | 0, _ | _, [] => result
    | fuel + 1, c :: rest => let (weights, rest) := collator.next c rest; go rest (result ++ weights) fuel

/-- Exchanges the weights of small and capital letters. -/
private def swapCase (weight : UInt16) : UInt16 :=
  if weight >= 2 && weight <= 6 then weight + 6
  else if weight >= 8 && weight <= 12 then weight - 6
  else if weight == 0x1C then 0x1D
  else if weight == 0x1D then 0x1C
  else weight

/-- Which of its two scripts a letter of Japanese belongs to: 1 for Hiragana and 2 for Katakana. -/
private def kana? (c : Char) : Option UInt8 :=
  let isBetween (first last : Char) : Bool := first <= c && c <= last
  if isBetween 'ぁ' 'ゖ' || c == 'ゝ' then some 1
  else if isBetween 'ァ' 'ヺ' || c == 'ヽ' || isBetween 'ㇰ' 'ㇿ' || isBetween 'ｦ' 'ﾝ' && c != 'ｰ' then some 2
  else none

/-- What a text is sorted by. The bytes of two keys are in the same order as the texts. -/
def key (collator : Collator) (text : String) : ByteArray :=
  let weights := collator.weights text
  let push (key : ByteArray) (weight : UInt16) : ByteArray :=
    if weight == 0 then key else (key.push (weight >>> 8).toUInt8).push weight.toUInt8
  let level (key : ByteArray) (weights : Array Weights) (part : Weights → UInt16) : ByteArray :=
    weights.foldl (init := (key.push 0).push 0) fun key weights => push key (part weights)
  let key := weights.foldl (init := .empty) fun key weights => push key weights.primary
  let key := level key (if collator.tailoring.isBackwards then weights.reverse else weights) (·.secondary)
  if !collator.isCaseSensitive then key else
  let key := level key weights fun weights => if collator.upperFirst then swapCase weights.tertiary else weights.tertiary
  if !collator.tailoring.hiraganaFirst then key else
  text.foldl (init := (key.push 0).push 0) fun key c => (kana? c).elim key key.push

/-- Whether a primary weight is one of white space, punctuation or symbols. Those of numbers and letters come after them. -/
private def isVariable (primary : UInt16) : Bool := primary >= 0x0201 && primary <= 0x1F45

/-- The primary weights of the numbers and letters in a text as `[1FA2 1FBC | | |]`, or `[| | |]` if it has none. -/
def primaryText (collator : Collator) (text : String) : String :=
  let hex (weight : UInt16) : String :=
    let digits := String.ofList ((Nat.toDigits 16 weight.toNat).map Char.toUpper)
    "".pushn '0' (4 - digits.length) ++ digits
  let weights := (collator.weights text).filterMap fun { primary, .. } => if primary == 0 || isVariable primary then none else some (hex primary ++ " ")
  s!"[{String.join weights.toList}| | |]"

end Collator

end Biber
