import Biber.Unicode

/-!
# Capitals

A dictionary has words as they are inside of a sentence. At its start, a word has a capital, and a heading can have nothing but
capitals.
-/

namespace Spell

/-- A word as its characters. -/
abbrev Letters := Array Char

/-- Which letters of a word are capitals. -/
inductive Capitals where
  | none
  /-- Only the first one. -/
  | first
  | all
  | some
deriving BEq, Repr

/-- How a language pairs capitals with small letters. -/
structure Alphabet where
  /-- Whether `I` is the capital of `ı`, and `İ` that of `i`. -/
  hasDotlessI : Bool := false
deriving Inhabited

namespace Alphabet

def lower (alphabet : Alphabet) (c : Char) : Char :=
  if alphabet.hasDotlessI && c == 'I' then 'ı'
  else if alphabet.hasDotlessI && c == 'İ' then 'i'
  else if c == 'ẞ' then c
  else Biber.Unicode.lowerLetter c

def upper (alphabet : Alphabet) (c : Char) : Char :=
  if alphabet.hasDotlessI && c == 'i' then 'İ'
  else Biber.Unicode.upperLetter c

/-- Makes all letters small. -/
def small (alphabet : Alphabet) (word : String) : String :=
  word.map alphabet.lower

/-- Makes all letters capitals. -/
def large (alphabet : Alphabet) (word : String) : String :=
  word.map alphabet.upper

/-- Makes the first letter a capital, and leaves the others as they are. -/
def withCapital (alphabet : Alphabet) (word : String) : String :=
  match word.toList with
  | [] => word
  | c :: rest => .ofList (alphabet.upper c :: rest)

def capitals (alphabet : Alphabet) (word : String) : Capitals :=
  let isCapital (c : Char) : Bool := alphabet.lower c != c
  let (capitals, others) := word.foldl (init := (0, 0)) fun (capitals, others) c =>
    if isCapital c then (capitals + 1, others)
    else if alphabet.upper c == c then (capitals, others + 1) else (capitals, others)
  let isFirst := word.toList.head?.any isCapital
  if capitals == 0 then .none
  else if capitals == 1 && isFirst then .first
  else if capitals + others == word.length then .all
  else .some

end Alphabet

end Spell
