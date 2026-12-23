import Spell.Compound
import Spell.CompoundRule

/-!
# Right and wrong words
-/

namespace Spell

namespace Dictionary

/-- Whether a word in the list is right by itself. -/
private def standsAlone (grammar : Grammar) (flags : FlagSet) : Bool :=
  !flags.has grammar.needAffix? && !flags.has grammar.onlyInCompound?

/-- What a dictionary says about a word. -/
inductive Verdict where
  | right
  /-- The dictionary does not know the word. It can still be right with other capitals, or if it is taken apart. -/
  | unknown
  /-- The dictionary says that the word is wrong. -/
  | forbidden
deriving BEq

/-- Looks a word up. `capitals` says which letters of it were capitals before, and `keepsCase` whether it can be a word that
forbids that. -/
def lookUp (dictionary : Dictionary) (word : String) (capitals : Capitals) (keepsCase : Bool) : Verdict :=
  let grammar := dictionary.grammar
  let entries := dictionary.entries word
  let right (flags : FlagSet) : Verdict := if flags.has grammar.keepCase? && !keepsCase then .unknown else .right
  if entries.head?.any (·.flags.has grammar.forbiddenWord?) then .forbidden else
  match entries.find? fun entry => (!entry.isHidden || capitals != .first) && standsAlone grammar entry.flags with
  | some entry => right entry.flags
  | none =>
    let asCompound (_ : Unit) : Verdict :=
      let first? := (if hasCompounds grammar then (dictionary.parts? word (capitals == .none)).bind (·.head?.map (·.form.entry)) else none)
        <|> if grammar.compoundRules.isEmpty then none else (dictionary.byRule? word 0 grammar.compoundRules.toList).bind (·.head?)
      first?.elim .unknown (right ·.flags)
    match dictionary.findForm? word (isFinished grammar) with
    | none => asCompound ()
    | some { entry := { flags, isHidden, .. }, .. } =>
      if flags.has grammar.forbiddenWord? then .forbidden
      else if flags.has grammar.onlyInCompound? || isHidden && capitals == .first then asCompound ()
      else right flags

/-- The first verdict that is not `unknown`. -/
def Verdict.orElse (verdict : Verdict) (other : Unit → Verdict) : Verdict :=
  if verdict == .unknown then other () else verdict

instance : OrElse Verdict := ⟨Verdict.orElse⟩

/-- The most places where `ss` can stand for `ß`. -/
private def mostSharps : Nat := 5

/-- The ways to read a word without capitals in which `ss` stands for `ß` in at least one place. Only `ẞ` is a capital of `ß`,
and most people write `SS`. -/
def withSharps (word : String) : List String :=
  (go mostSharps word.toList).tail.map .ofList
where
  /- The word as it is comes first. -/
  go : Nat → List Char → List (List Char)
    | 0, rest => [rest]
    | _, [] => [[]]
    | fuel + 1, 's' :: 's' :: rest =>
      let ways := go fuel rest
      ways.map ('s' :: 's' :: ·) ++ ways.map ('ß' :: ·)
    | fuel + 1, c :: rest => (go (fuel + 1) rest).map (c :: ·)

/-- The first place from `start` on where a text is in a word. -/
def placeOf? (text word : String) (start : Nat) : Option Nat :=
  (List.range' start (word.utf8ByteSize + 1 - text.utf8ByteSize - start)).find? fun k =>
    String.Pos.Raw.extract word ⟨k⟩ ⟨k + text.utf8ByteSize⟩ == text

/-- Looks a word up with the capitals that it can have in the dictionary. -/
def lookUpCases (dictionary : Dictionary) (word : String) : Verdict :=
  let grammar := dictionary.grammar
  let alphabet := grammar.alphabet
  let small := alphabet.small word
  let capitals := alphabet.capitals word
  let hasSharp := grammar.checksSharps && word.contains 'ß'
  dictionary.lookUp word capitals true <|>
  match capitals with
  | .none | .some => .unknown
  | .first => dictionary.lookUp small capitals hasSharp
  | .all =>
    if grammar.checksSharps && (withSharps small ++ withSharps (alphabet.withCapital small)).any fun word =>
      dictionary.lookUp word capitals true == .right then .right else
    (match (placeOf? "'" small 0).filter (· + 1 < small.utf8ByteSize) with
      | none => .unknown
      | some place =>
        let stop : String.Pos.Raw := ⟨place + 1⟩
        let word := String.Pos.Raw.extract small 0 stop
          ++ alphabet.withCapital (String.Pos.Raw.extract small stop small.rawEndPos)
        dictionary.lookUp word capitals true <|> dictionary.lookUp (alphabet.withCapital word) capitals true) <|>
    dictionary.lookUp (alphabet.withCapital small) capitals false <|> dictionary.lookUp small capitals false

/-- Whether a word is a number. -/
def isNumber (word : String) : Bool :=
  let rec go : Bool → List Char → Bool
    | wasDigit, [] => wasDigit
    | wasDigit, c :: rest => if c.isDigit then go true rest else wasDigit && [',', '.', '-'].contains c && go false rest
  go false word.toList

/-- How often a text is in a word, without counting places that overlap. -/
def count (text word : String) : Nat :=
  go 0 (word.utf8ByteSize + 1)
where
  go (start : Nat) : Nat → Nat
    | 0 => 0
    | fuel + 1 =>
      match placeOf? text word start with
      | some place => 1 + go (place + max 1 text.utf8ByteSize) fuel
      | none => 0

/-- The most bytes that a word can have. -/
def longest : Nat := 299

/-- The fewest bytes that a word has after one of the `beginnings`. Shorter ones are too often there by chance. -/
private def shortestRest : Nat := 5

/-- Whether a word is right, either with the characters that the dictionary has in place of others or as it is. For example, the
Latin one takes `ads` for `ass`, but has the word `adsunt`. A part of a word is looked up like a word, so it can have characters
replaced again, as in Marathi, where `ं` stands for `े` only at the end. It has to be shorter than the word that it is a part of. -/
partial def isRight (dictionary : Dictionary) (word : String) (longest : Nat := longest) : Bool :=
  let replaced := dictionary.grammar.input.apply word
  isRightAsItIs replaced || replaced != word && isRightAsItIs word
where
  isRightAsItIs (word : String) : Bool :=
    if longest < word.utf8ByteSize then false else
    let grammar := dictionary.grammar
    let word := grammar.withoutIgnored word
    let stem := (word.dropEndWhile (· == '.')).toString
    if stem.isEmpty || isNumber stem then true else
    let verdict := dictionary.lookUpCases stem <|> (if stem == word then .unknown else dictionary.lookUpCases (stem ++ "."))
    if verdict != .unknown then verdict == .right else
    let whole := stem.utf8ByteSize
    let isPartRight (start stop : Nat) : Bool := dictionary.isRight (String.Pos.Raw.extract stem ⟨start⟩ ⟨stop⟩) (whole - 1)
    let small := grammar.alphabet.small stem
    if !dictionary.mistakes.any (small.startsWith ·) && dictionary.beginnings.any fun beginning => small.startsWith beginning &&
        beginning.utf8ByteSize + shortestRest ≤ whole && isPartRight beginning.utf8ByteSize whole then true else
    let count := grammar.breaks.foldl (init := 0) fun count point =>
      if point.isAtStart || point.isAtEnd then count else count + Dictionary.count point.text stem
    if count >= 10 then false else
    grammar.breaks.any fun point =>
      let size := point.text.utf8ByteSize
      if whole <= size then false
      else if point.isAtStart then stem.startsWith point.text && isPartRight size whole
      else if point.isAtEnd then stem.endsWith point.text && isPartRight 0 (whole - size)
      else match placeOf? point.text stem 0 with
        | none | some 0 => false
        | some place => (place :: (placeOf? point.text stem (place + 1)).toList).any fun k =>
          k + size < whole && isPartRight (k + size) whole
            && (isPartRight 0 k || grammar.isHungarian && isPartRight 0 (k + size))

end Dictionary

/-- Whether a word is right in a text, by at least one of these dictionaries. Without any, nothing is known to be wrong. `word`
lacks the dot after it, without which a dictionary may not have short forms such as `bzw.`, but has the hyphen that it can end
with, as in `Forschungs- und Entwicklungskosten`. -/
def isRightInText (dictionaries : List Dictionary) (word : String) : Bool :=
  dictionaries.isEmpty || dictionaries.any fun dictionary =>
    dictionary.isRight s!"{word}." || word.endsWith "-" && dictionary.isRight (word.dropEnd 1).copy

end Spell
