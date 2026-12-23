import Index.Entry

/-!
# The order of entries

For some entries, the comparisons that makeindex makes contradict each other. What it writes then depends on the rest of the
index, and may even be nothing, because it crashes. Here the same entries always come out the same, so there the two can differ:
see `compareSpelling` and `orderPage`. Of entries that say the same, the first one stays.
-/

namespace Index

open scoped Bib

/-! ## Texts -/

/-- The main groups of an index. -/
inductive Group where
  | symbols | numbers | words
deriving BEq

/-- The value of a text that consists of digits only. It has 32 bits. -/
private def numberValue? (text : ByteArray) : Option Int32 :=
  if text.toList.all Bib.isNumeric then
    some <| text.foldl (fun value c => value * 10 + .ofNat (c - '0').toNat) 0
  else none

/-- A word in which the German commands for umlauts and ß are written as two letters, such as `ae` for `"a`. -/
def expandUmlauts (text : ByteArray) : ByteArray := ⟨(go text.toList).toArray⟩ where
  go : List UInt8 → List UInt8
    | c :: next :: rest =>
      if c != '"' then c :: go (next :: rest)
      else if "aouAOU".toUTF8.toList.contains next then next :: 'e' :: go rest
      else if next == 's' then 's' :: 's' :: go rest
      else c :: go (next :: rest)
    | short => short

/-- A text without the commands that count as letters. -/
def plainText (options : Options) (text : ByteArray) : ByteArray :=
  if options.isGerman then expandUmlauts text else text

/-- What a word looks like when blanks do not count. Of two blanks in a row, the second does, and one at the end becomes a null
character. -/
private def dropBlanks (text : ByteArray) : ByteArray := ⟨(go text.toList).toArray⟩ where
  go : List UInt8 → List UInt8
    | c :: rest =>
      if c != ' ' then c :: go rest
      else match rest with
        | next :: rest => next :: go rest
        | [] => [0]
    | [] => []

/-- The group of a text. makeindex puts −1 for symbols and −2 for words where other texts have their value, and so takes numbers
with these values for them. -/
def groupOf (options : Options) (text : ByteArray) : Group :=
  match numberValue? text with
  | some (-1) => .symbols
  | some (-2) => .words
  | some _ => .numbers
  | none =>
    let first : UInt8 := (plainText options text)[0]?.getD 0
    if first > ' ' && first < 127 && !Bib.isAlpha first then .symbols else .words

/-- What decides about the place of a text. The first difference counts. -/
private structure Rank where
  group : Nat
  value : Int32 := 0
  /-- The text without what counts only for two texts that are the same otherwise. -/
  folded : ByteArray := .empty
  text : ByteArray := .empty

/-- Compares two texts that are the same apart from capitals, commands, and blanks, as German dictionaries do. Small letters
come first, and then texts without commands. For a blank and a letter, makeindex has no order: the one that it asks about first
comes first. -/
private def compareSpelling (a b : ByteArray) : Ordering :=
  let (expandedA, expandedB) := (expandUmlauts a, expandUmlauts b)
  let isCapital (c : UInt8) := Bib.toLower c != c
  match (expandedA.toList.zip expandedB.toList).find? fun (c, d) => c != d with
  | some (c, d) => (compare (isCapital c) (isCapital d)).then (compare c d)
  | none => (compare (expandedA != a) (expandedB != b)).then (compare a b)

private def Rank.compare (options : Options) (a b : Rank) : Ordering :=
  (Ord.compare a.group b.group).then <| (Ord.compare a.value b.value).then <| (Ord.compare a.folded b.folded).then <|
    if options.isGerman then compareSpelling a.text b.text else Ord.compare a.text b.text

private def rankOf (options : Options) (text : ByteArray) : Rank :=
  let plain := plainText options text
  let word : Rank :=
    let kept := if options.ignoresBlanks then dropBlanks plain else plain
    { group := 2, folded := if options.usesLocale || options.isThai then plain else Bib.lowerCase kept, text }
  let value := (numberValue? text).getD 0
  match groupOf options text with
  | .symbols => { group := 0, value := if (text[0]?).any Bib.isNumeric then 1 else 0, folded := plain, text }
  | .numbers =>
    -- Those with negative values are in the order of words.
    if value < 0 then word else { group := if options.isGerman then 3 else 1, value }
  | .words => word

/-! ## Entries -/

/-- An entry with what decides about its place. -/
private structure Ranked where
  entry : Entry
  /-- Two for each level. The second is for what is written instead of the key, if there is something. -/
  ranks : Array (Option Rank)
deriving Inhabited

private def Ranked.of (options : Options) (entry : Entry) : Ranked :=
  let rank? (text : ByteArray) := if text.isEmpty then none else some (rankOf options text)
  { entry, ranks := entry.keys.flatMap fun key => #[rank? key.sort, rank? key.actual] }

/-- Compares the keys and the pages of two entries. -/
private def Ranked.compare (options : Options) (a b : Ranked) : Ordering :=
  let order := Array.compareLex (a₁ := a.ranks) (a₂ := b.ranks) fun
    | some a, some b => a.compare options b
    | a?, b? => Ord.compare a?.isSome b?.isSome
  order.then (a.entry.page.compare b.entry.page)

/-- Puts the entries for one key on one page in order, and leaves out those that say the same as others. Ranges start and end
where the author wants it, and between that the commands around the page number decide.

makeindex compares the commands of two entries also if a range starts or ends between them, and then no order may fit all its
comparisons. With few exceptions, this one gives what makeindex writes most often. -/
private def orderPage (entries : List Entry) : List Entry :=
  let isPlain (entry : Entry) := entry.range?.isNone
  let entries := entries.eraseDupsBy fun a b => isPlain a && isPlain b && a.encap == b.encap
  (entries.splitBy fun a b => isPlain a && isPlain b).flatMap (·.mergeSort fun a b => (compare a.encap b.encap).isLE)

/-- How often a merge sort compares at most. The one in the library doesn't tell how often it did. -/
private def maxComparisons (count : Nat) : Nat :=
  let levels := if count < 2 then 0 else (count - 1).log2 + 1
  count * levels + 1 - 2 ^ levels

/-- Puts the entries in order, and leaves out those that say the same as others. -/
def sortEntries (options : Options) (entries : Array Entry) : IndexM (Array Entry) := do
  say ["Sorting entries..."]
  let sorted := (entries.map (Ranked.of options)).mergeSort fun a b => (a.compare options b).isLE
  let pages := sorted.toList.splitBy fun a b => a.compare options b == .eq
  let comparisons := maxComparisons entries.size
  for step in [0:comparisons:1500] do progress step 1500
  say [s!"done ({comparisons} comparisons).\n"]
  return (pages.flatMap fun page => orderPage (page.map (·.entry))).toArray

end Index
