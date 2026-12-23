import Spell.Check
import Spell.Cost

/-!
# Suggestions

Which words a person may have wanted to write. Each word that is like the wrong one has a cost, and those with the lowest costs are
suggested.
-/

namespace Spell

namespace Dictionary

/-- The most words to suggest. -/
private def mostSuggestions : Nat := 8

/-- How much more a word can cost than the best one. -/
private def mostBehind : Nat := 12

/-- The words that were found so far, with their costs. -/
private abbrev Found := Std.HashMap String Nat

private def Found.add (found : Found) (word : String) (cost : Nat) : Found :=
  found.alter word fun other? => some (other?.elim cost (min cost))

private def Found.best (found : Found) : Nat :=
  found.fold (init := 1000) fun best _ cost => min best cost

/-- The most a word can cost to be suggested. In a longer word, more can be wrong. -/
private def mostCost (written : Letters) : Nat := 12 + 2 * min written.size 14

/-- Adds a word to those that were found, if it is right with small letters or with a capital at its start. It costs at most
`most`. -/
private def tryOut (dictionary : Dictionary) (written : Weighed) (isRight : String → Bool) (found : Found) (most : Nat)
    (letters : Letters) : Found :=
  let word := String.ofList letters.toList
  let capital := dictionary.grammar.alphabet.withCapital word
  let cost (_ : Unit) : Nat := min most (Mistake.cost written (.of letters) 100)
  if isRight word then found.add word (cost ()) else if capital != word && isRight capital then found.add capital (cost ()) else found

/-- What a person can have meant if some letters have one small mistake. With each comes the most that it costs. -/
private def corrected (dictionary : Dictionary) (letters : Letters) : Array (Nat × Letters) :=
  let { grammar, .. } := dictionary
  (Mistake.replacements dictionary letters).map (5, ·) ++ (Mistake.moves letters).map (10, ·)
    ++ (Mistake.related grammar letters ++ Mistake.around grammar letters 0 letters.size).map (100, ·)

/-- Words with one small mistake less. What the language lists for a mistake can be several words. -/
private def withoutMistake (dictionary : Dictionary) (written : Weighed) (found : Found) : Found :=
  let isRight (text : String) : Bool :=
    dictionary.isSimple text || text.contains ' ' && (text.splitOn " ").all dictionary.isSimple
  (dictionary.corrected written.letters).foldl (init := found) fun found (most, letters) =>
    dictionary.tryOut written isRight found most letters

/-- Two words that a person wrote without the space between them, or with one in place of a hyphen. -/
private def inTwo (dictionary : Dictionary) (written : Letters) (found : Found) : Found :=
  let withItsCapitals? (word : String) : Option String :=
    [word, dictionary.grammar.alphabet.withCapital word].find? dictionary.isSimple
  (List.range' 1 (written.size - 1)).foldl (init := found) fun found k =>
    let first := String.ofList (written.extract 0 k).toList
    let second := String.ofList (written.extract k written.size).toList
    let found := [" ", "-"].foldl (init := found) fun found between =>
      let word := first ++ between ++ second
      if dictionary.isSimple word then found.add word 5 else found
    if dictionary.grammar.hasNoSplits || k < 2 || written.size - k < 2 then found
    else match withItsCapitals? first, withItsCapitals? second with
      | some first, some second => found.add (first ++ " " ++ second) (if min k (written.size - k) < 3 then 16 else 11)
      | _, _ => found

/-- The most letters of a part of a compound in which this looks for a mistake. -/
private def longestPart : Nat := 30

/-- How many corrected parts of compounds are looked up. Nearly all words need far fewer, but there is no end to them for a long row of
letters if the language has very short parts. -/
private def mostParts : Nat := 40000

/-- How many corrected compounds are looked up. -/
private def mostCompounds : Nat := 400

/-- Compounds with one small mistake less. The mistake is in one of the parts, so all before that one is the beginning of a
compound, and all after it the end of one. -/
private def compoundsWithoutMistake (dictionary : Dictionary) (written : Weighed) (found : Found) : Found := Id.run do
  let { alphabet, .. } := dictionary.grammar
  let { letters, .. } := written
  let size := letters.size
  let spellings := [letters, letters.modify 0 alphabet.upper].eraseDups
  let places := spellings.toArray.flatMap fun letters =>
    let (beginnings, ends) := dictionary.seams letters
    beginnings.flatMap fun start =>
      (ends.filter fun stop => start < stop && stop - start <= min longestPart (size - 1)).map fun stop => (letters, start, stop)
  -- Letters that changed places can also belong to two parts.
  let mut compounds : Std.HashMap Letters Nat := .ofArray ((Array.range (size - 1)).map fun k => (letters.swapIfInBounds k (k + 1), 100))
  let mut parts := 0
  for (letters, start, stop) in places.qsort fun (_, start, stop) (_, start', stop') => stop - start < stop' - start' do
    if parts >= mostParts then break
    let corrected := dictionary.corrected (letters.extract start stop)
    parts := parts + corrected.size
    for (most, part) in corrected do
      if dictionary.canBePart part (start == 0) (stop == size) then
        let compound := letters.extract 0 start ++ part ++ letters.extract stop size
        compounds := compounds.alter (compound.modify 0 alphabet.lower) fun other? => some (other?.elim most (min most))
  let costs := compounds.toArray.map fun (letters, most) => (min most (Mistake.cost written (.of letters) 100), letters)
  let ranked := costs.qsort fun (cost, letters) (cost', others) => cost < cost' || cost == cost' && letters.lex others
  let mut found := found
  for (cost, letters) in ranked.take mostCompounds do
    if mostSuggestions <= found.fold (init := 0) fun better _ other => if other <= cost then better + 1 else better then break
    found := dictionary.tryOut written dictionary.isRight found cost letters
  return found

/-! ## Words with more mistakes -/

/-- A stem of the list that is like the wrong word without its affixes. -/
private structure Likeness where
  cost : Nat
  stem : String
  flags : List FlagSet
  /-- The prefix that the wrong word has. -/
  prefix? : Option Affix

/-- How many stems have their forms compared. -/
private def mostStems : Nat := 40

private def lettersOf (alphabet : Alphabet) (word : String) : Letters :=
  word.foldl (init := Array.mkEmpty word.length) fun letters c => letters.push (alphabet.lower c)

/-- The stems in the list that are most like the start of a word, or like the start of what comes after a prefix. -/
private def similarStems (dictionary : Dictionary) (written : Letters) : Array Likeness :=
  let { grammar := { alphabet, prefixes, .. }, words, .. } := dictionary
  let limit := mostCost written
  let word := String.ofList written.toList
  let targets := prefixes.all.foldl (init := #[(written, #[])]) fun targets affix =>
    if affix.text.isEmpty || written.size < affix.text.length + 3 || !word.startsWith affix.text then targets else
    let rest := affix.strip.toList.toArray ++ written.drop affix.text.length
    match targets.findIdx? (·.1 == rest) with
    | some k => targets.modify k fun (rest, affixes) => (rest, affixes.push affix)
    | none => targets.push (rest, #[affix])
  let targets := targets.map fun (letters, affixes) =>
    -- The first letter is seldom wrong, but it can have changed places with the second one.
    ((letters.take 2).flatMap fun c => #[c, alphabet.upper c], Weighed.of letters, affixes)
  words.fold (init := #[]) fun stems word flags =>
    let start := String.Pos.Raw.get word 0
    targets.foldl (init := stems) fun stems (starts, letters, affixes) =>
      if !starts.contains start || word.length > letters.letters.size + 4 then stems else
      let prefix? := affixes.find? fun affix => flags.any (·.contains affix.flag)
      if prefix?.isNone && !affixes.isEmpty then stems else
      let worst := if stems.size < mostStems then limit else min limit ((stems.back?.map (·.cost)).getD limit)
      let cost := Mistake.cost letters (.of (lettersOf alphabet word)) worst (isStem := true)
      if cost > worst then stems else
      let place := (stems.findIdx? (·.cost > cost)).getD stems.size
      (stems.insertIdx! place { cost, stem := word, flags, prefix? }).take mostStems

/-- The suffixes that a word can have in the end, even with a mistake in it. There can be many thousands of others. -/
private def likelySuffixes (dictionary : Dictionary) (written : Letters) : Array Affix :=
  let alphabet := dictionary.grammar.alphabet
  let ends := (written.extract (written.size - 2) written.size)
  let most := 24
  dictionary.grammar.suffixes.all.filter fun affix =>
    let size := affix.text.length
    size == 0 || size <= written.size && (size == 1 || affix.text.toList.any ends.contains)
      && Mistake.cost (.of (written.extract (written.size - size) written.size)) (.of (lettersOf alphabet affix.text)) most <= most

/-- The forms of stems that are like a word, with their costs, the best ones first. -/
private def similarForms (dictionary : Dictionary) (written : Weighed) : Array (Nat × String) :=
  let limit := mostCost written.letters
  let suffixes := dictionary.likelySuffixes written.letters
  let forms := (dictionary.similarStems written.letters).flatMap fun { stem, flags, prefix?, .. } =>
    let letters := stem.toList.reverse
    let suffixed := suffixes.filterMap fun suffix =>
      if flags.any (·.contains suffix.flag) && suffix.condition.holds letters && stem.endsWith suffix.strip then
        some ((stem.dropEnd suffix.strip.length).copy ++ suffix.text) else none
    let withPrefix (word : String) : Option String := match prefix? with
      | none => some word
      | some affix => if affix.condition.holds word.toList && word.startsWith affix.strip then
          some (affix.text ++ (word.drop affix.strip.length).copy) else none
    (#[stem] ++ suffixed).filterMap withPrefix
  let costs := forms.map fun word => (Mistake.cost written (.of (lettersOf dictionary.grammar.alphabet word)) limit, word)
  (costs.filter (·.1 <= limit)).qsort fun (one, _) (other, _) => one < other

/-- Adds words of the list and their forms that are like a word, as long as they are not much worse than the best ones. -/
private def similar (dictionary : Dictionary) (written : Weighed) (found : Found) : Found :=
  let (found, _) := (dictionary.similarForms written).foldl (init := (found, found.best)) fun (found, best) (cost, word) =>
    if cost > best + mostBehind || !dictionary.isSimple word then (found, best) else (found.add word cost, min best cost)
  found

/-- The words with the lowest costs, the best ones first. -/
private def best (words : Array (Nat × String)) : List (Nat × String) :=
  let sorted := (words.qsort fun (cost, word) (cost', other) => cost < cost' || cost == cost' && word < other).toList
  let least := (sorted.head?.map (·.1)).getD 0
  ((sorted.takeWhile (·.1 <= least + mostBehind)).eraseDupsBy (·.2 == ·.2)).take mostSuggestions

/-- Words in place of one that is wrong, with their costs. They have capitals where it has them. -/
private def inPlaceOf (dictionary : Dictionary) (word : String) : Array (Nat × String) :=
  let alphabet := dictionary.grammar.alphabet
  let capitals := alphabet.capitals word
  let written := Weighed.of (alphabet.small word).toList.toArray
  let found := dictionary.tryOut written dictionary.isSimple {} 1 written.letters
  let found := dictionary.withoutMistake written found
  let found := dictionary.inTwo written.letters found
  let found := dictionary.similar written found
  let found := if found.best <= 10 || !hasCompounds dictionary.grammar then found else dictionary.compoundsWithoutMistake written found
  (found.toArray.filter fun (found, _) => !found.endsWith "-" || word.endsWith "-").map fun (found, cost) =>
    let isSmall := alphabet.capitals found == Capitals.none
    match capitals with
    | .all => (cost, if word.length > 1 then alphabet.large found else found)
    | .some => (cost, found)
    | _ =>
      -- Someone who wrote fewer capitals than a name has seldom means it.
      let cost := if isSmall || alphabet.capitals found == capitals then cost else cost + 3
      (cost, if isSmall && capitals == .first then alphabet.withCapital found else found)

/-- Words in place of one with hyphens in which one or two of the parts between them are wrong. -/
private def inPlaceOfParts (dictionary : Dictionary) (word : String) : Array (Nat × String) :=
  let parts := (word.splitOn "-").map fun part => (part, dictionary.isRight part)
  let wrong := parts.countP (!·.2)
  if parts.length < 2 || wrong == 0 || wrong > 2 then #[] else
  let ways := parts.map fun (part, isRight) => if isRight then [(0, part)] else best (dictionary.inPlaceOf part)
  let words := ways.tail.foldl (init := ways.head!) fun starts ways =>
    starts.flatMap fun (cost, start) => ways.map fun (cost', part) => (cost + cost', s!"{start}-{part}")
  words.toArray.filter (dictionary.isRight ·.2)

/-- Words in place of one such as `nonadditve`, in which something is wrong after one of the `beginnings`. -/
private def inPlaceOfRest (dictionary : Dictionary) (word : String) : Array (Nat × String) :=
  let small := dictionary.grammar.alphabet.small word
  (dictionary.beginnings.filter (small.startsWith ·)).toArray.flatMap fun beginning =>
    let (start, rest) := ((word.take beginning.length).copy, (word.drop beginning.length).copy)
    if dictionary.isRight rest then #[] else
    ((best (dictionary.inPlaceOf rest)).toArray.map fun (cost, rest) => (cost, start ++ rest)).filter (dictionary.isRight ·.2)

/-- The most letters of a word to look for others in place of it. That takes far longer for a long one, and nobody means those. -/
private def mostLetters : Nat := 100

/-- All that a dictionary has in place of a word that is wrong, with the costs. -/
private def candidates (dictionary : Dictionary) (word : String) : Array (Nat × String) :=
  let grammar := dictionary.grammar
  let word := grammar.withoutIgnored (grammar.input.apply word)
  (dictionary.inPlaceOf word ++ dictionary.inPlaceOfParts word ++ dictionary.inPlaceOfRest word).map fun (cost, word) =>
    (cost, grammar.output.apply word)

end Dictionary

/-- Suggests words of these dictionaries in place of one that is wrong in all of them, the best ones first. -/
def suggest (dictionaries : List Dictionary) (word : String) : List String :=
  if Dictionary.mostLetters < word.length then [] else
  (Dictionary.best (dictionaries.toArray.flatMap (·.candidates word))).map (·.2)

end Spell
