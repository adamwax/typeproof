import Spell.Letters

/-!
# What mistakes cost

How much one word is like another. It costs little to get from one to the other through mistakes that people often make. One
letter that has nothing to do with the right one costs ten.
-/

namespace Spell

/-- A word with what there is to know about its letters. -/
structure Weighed where
  letters : Letters
  /-- The letters without their accents. -/
  plain : Letters
  /-- What it costs if each letter is missing or one too many. It is less if the same letter is next to it. -/
  single : Array Nat

private def withoutAccents (c : Char) : Char :=
  if c.val < 0x80 then c else ((Biber.Unicode.nfd c.toString).toList.head?).getD c

def Weighed.of (letters : Letters) : Weighed where
  letters
  plain := letters.map withoutAccents
  single := letters.mapIdx fun k c =>
    if k > 0 && letters[k - 1]? == some c || letters[k + 1]? == some c then 4
    else if c == '-' || c == '\'' || c == ' ' || c == '.' then 5
    else 9

namespace Mistake

private def isVowel (c : Char) : Bool :=
  c == 'a' || c == 'e' || c == 'i' || c == 'o' || c == 'u' || c == 'y'

private def costOfSwap : Nat := 6

/-- What it costs that the first letter is wrong. People seldom make this mistake. -/
private def costOfFirst : Nat := 5

/-- What it costs that so many letters come after a stem. A few are mostly a suffix. -/
private def costOfEnd (letters : Nat) : Nat := letters * letters / 4

/-- How much it costs to get from what a person wrote to a word. Nothing more than `most` is of interest. With `isStem`, more
letters can come after the word. -/
def cost (written word : Weighed) (most : Nat) (isStem := false) : Nat := Id.run do
  let size := word.letters.size
  let mut twoBefore : Array Nat := #[]
  let mut before := word.single.foldl (init := #[0]) fun row cost => row.push (row.back! + cost)
  let mut best := most + 1
  for i in [0:written.letters.size] do
    let c := written.letters[i]!
    let plain := written.plain[i]!
    let removed := written.single[i]!
    let mut last := before[0]! + removed
    let mut row := (Array.mkEmpty (size + 1)).push last
    let mut least := last
    for j in [0:size] do
      let d := word.letters[j]!
      let other := if c == d then 0 else
        let plain' := word.plain[j]!
        if plain == plain' then 3 else if isVowel plain && isVowel plain' then 7 else 10
      let mut cost := min (before[j]! + other) (min (before[j + 1]! + removed) (last + word.single[j]!))
      if i > 0 && j > 0 && word.letters[j - 1]! == c && written.letters[i - 1]! == d then
        cost := min cost (twoBefore[j - 1]! + costOfSwap)
      row := row.push cost
      last := cost
      least := min least cost
    if isStem then best := min best (last + costOfEnd (written.letters.size - 1 - i))
    if least > most then return best
    twoBefore := before
    before := row
  let cost := if isStem then best else before.back!
  return if written.plain[0]? == word.plain[0]? then cost else cost + costOfFirst

end Mistake

end Spell
