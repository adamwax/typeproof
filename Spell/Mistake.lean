import Spell.Dictionary

/-!
# Mistakes

What a person may have wanted to write, if the word that is there has one small mistake.
-/

namespace Spell

namespace Mistake

/-- Whether some letters are in a word from the place `k` on. -/
private def isAt (letters word : Letters) (k : Nat) : Bool :=
  k + letters.size <= word.size && letters.size.all fun j _ => letters[j] == word[k + j]!

/-- Letters in place of others, as they are listed for the language. `hasEdges` says whether to look for those that only count at
the start or the end of a word. -/
def replacements (dictionary : Dictionary) (word : Letters) (hasEdges := true) : Array Letters :=
  (Array.range word.size).flatMap fun k => (dictionary.replacements.getD word[k]! #[]).filterMap fun rule =>
    let stop := k + rule.pattern.size
    if isAt rule.pattern word k && (hasEdges || !(rule.isAtStart || rule.isAtEnd)) && (!rule.isAtStart || k == 0)
        && (!rule.isAtEnd || stop == word.size) then
      some (word.extract 0 k ++ rule.text ++ word.extract stop word.size)
    else none

/-- The most words to try that have other letters in some places. Where many letters have accents, there are far more of them. -/
private def mostRelated : Nat := 500

/-- Other letters that people confuse with those that are there, such as `u` and `ü`: first in one place, then in two and more. -/
def related (grammar : Grammar) (word : Letters) : Array Letters :=
  (go (word.size + 1) #[(0, word)] #[]).take mostRelated
where
  /- Each word is there with the place from which on it can change. -/
  go : Nat → Array (Nat × Letters) → Array Letters → Array Letters
    | 0, _, found => found
    | fuel + 1, words, found =>
      let next := words.flatMap fun (start, word) => (Array.range' start (word.size - start)).flatMap fun k =>
        grammar.related.flatMap fun group => (group.filter fun text => isAt text word k).flatMap fun text =>
          (group.filter (· != text)).map fun other => (k + other.size, word.extract 0 k ++ other ++ word.extract (k + text.size))
      let found := found ++ next.map (·.2)
      if next.isEmpty || found.size >= mostRelated then found else go fuel next found

/-- Words that become this one through a mistake with a letter from `start` to before `stop`: one that is missing, one too many,
another one, or two neighbors that changed places. -/
def around (grammar : Grammar) (word : Letters) (start stop : Nat) : Array Letters :=
  let places := Array.range' start (min stop word.size - start)
  let letters := (grammar.tryCharacters.filter fun c => grammar.alphabet.lower c == c).toArray
  places.map word.eraseIdx!
    ++ (places.filter (· + 1 < word.size)).map (fun k => word.swapIfInBounds k (k + 1))
    ++ letters.flatMap fun c => (places.filter (word[·]! != c)).map (word.set! · c)
      ++ (places.push (min stop word.size)).map (word.insertIdx! · c)

/-- Words that become this one if letters are not where they belong: one that is a few places away, two that far apart that
changed places, or in a short word two pairs of neighbors. -/
def moves (word : Letters) : Array Letters :=
  let size := word.size
  let pairs := (Array.range size).flatMap fun i => (Array.range' (i + 2) (min 3 (size - i - 2))).map (i, ·)
  let swap (word : Letters) (k : Nat) : Letters := word.swapIfInBounds k (k + 1)
  let isShort := 4 <= size && size <= 6
  pairs.flatMap (fun (i, j) => #[word.swapIfInBounds i j, (word.eraseIdx! i).insertIdx! j word[i]!, (word.eraseIdx! j).insertIdx! i word[j]!])
    ++ if !isShort then #[] else
      (Array.range (size - 3)).flatMap fun i => (Array.range' (i + 2) (size - 3 - i)).map fun j => swap (swap word i) j

end Mistake

end Spell
