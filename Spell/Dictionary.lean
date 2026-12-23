import Spell.Grammar

/-!
# Word lists

A word list (`.dic`) has a word in each line, and after a slash its flags. The same word can come more than once.
-/

namespace Spell

/-- The words of a language and its grammar. -/
structure Dictionary where
  grammar : Grammar := {}
  /-- The flags of each word, once for each time that it is in the list. -/
  words : Std.HashMap String (List FlagSet) := {}
  /-- The flags of the words that have capitals after the first letter, under a spelling with a capital only at the start. This is
  how a word that has nothing but capitals finds them. -/
  capitalized : Std.HashMap String FlagSet := {}
  /-- What to try first for a word that is wrong, by the first characters of the patterns. -/
  replacements : Std.HashMap Char (Array Replacement) := {}
  /-- What makes another right word out of one if it stands before it, such as `non`. The files of a dictionary have none of this. -/
  beginnings : List String := []
  /-- What looks as if it were made that way but is a mistake, by its first letters. -/
  mistakes : List String := []
deriving Inhabited

namespace Dictionary

/-- Where the word and the flags of a line end. What describes the word comes after a tab, or after a space and two letters
with a colon. -/
private def endOfFields (line : ByteArray) : Nat :=
  let isLetter (k : Nat) : Bool := line[k]?.any fun byte => byte >= 97 && byte <= 122
  go isLetter 0 line.size
where
  go (isLetter : Nat → Bool) (k : Nat) : Nat → Nat
    | 0 => k
    | fuel + 1 =>
      let byte := line.get! k
      if byte == 9 || byte == 13 then k
      else if byte == 32 && isLetter (k + 1) && isLetter (k + 2) && line[k + 3]? == some ':'.toUInt8 then k
      else go isLetter (k + 1) fuel

private def withoutBackslashes (word : ByteArray) : ByteArray :=
  if word.toList.contains '\\'.toUInt8 then
    ((Grammar.text word).replace "\\/" "/").toUTF8
  else word

private def add (words : Std.HashMap String (List FlagSet)) (word : String) (flags : FlagSet) :
    Std.HashMap String (List FlagSet) :=
  words.alter word fun
    | none => some [flags]
    | some others => some (others ++ [flags])

/-- What people write in place of a word, from the fields after it that start with `ph:`. A star at the end means that the last
letter of both can be another one, and an arrow that the field is for something else than the word. -/
private def replacementsIn (fields : ByteArray) (word : String) : List Replacement :=
  let replacements := (Grammar.fields fields).flatMap fun field =>
    match (Grammar.text field).dropPrefix? "ph:" with
    | none => []
    | some field =>
      let pattern := field.copy
      match pattern.splitOn "->" with
      | [pattern, text] => [Grammar.readReplacement pattern text]
      | _ =>
        if pattern.endsWith "*" then [Grammar.readReplacement (pattern.dropEnd 2).copy (word.dropEnd 1).copy]
        else [Grammar.readReplacement pattern word, Grammar.readReplacement pattern.capitalize word]
  replacements.filter (!·.text.isEmpty)

/-- What has been read of a word list, and the flags in it as they are written there. Many words have the same ones, and then
share them. -/
private abbrev Reading := Dictionary × Std.HashMap ByteArray FlagSet

private def withReplacements (dictionary : Dictionary) (replacements : List Replacement) : Dictionary :=
  { dictionary with replacements := replacements.foldl (init := dictionary.replacements) fun all rule =>
      match rule.pattern[0]? with
      | none => all
      | some first => all.alter first fun rules? => some ((rules?.getD #[]).push rule) }

private def addLine (reading : Reading) (line : ByteArray) : Reading :=
  let (dictionary, known) := reading
  let grammar := dictionary.grammar
  let stop := endOfFields line
  let fields := line.extract stop line.size
  let line := line.extract 0 stop
  let (word, flags?) := Grammar.splitFlags line
  let word := grammar.withoutIgnored (Grammar.text (withoutBackslashes word))
  let (flags, known) : FlagSet × _ := match flags? with
    | none => ({}, known)
    | some field => match known[field]? with
      | some flags => (flags, known)
      | none =>
        let flags := grammar.readFlags field
        (flags, known.insert field flags)
  let hidden := match grammar.alphabet.capitals word with
    | .none | .first => false
    | .all => !flags.flags.isEmpty
    | .some => true
  let dictionary := if fields.isEmpty then dictionary else dictionary.withReplacements (replacementsIn fields word)
  let dictionary := { dictionary with words := add dictionary.words word flags }
  if hidden && !flags.has grammar.forbiddenWord? then
    let word := grammar.alphabet.withCapital (grammar.alphabet.small word)
    ({ dictionary with capitalized := dictionary.capitalized.insertIfNew word flags }, known)
  else (dictionary, known)

/-- Reads the two files of a dictionary. `more` has lines in UTF-8 to add to the word list. -/
def read (affixes words : ByteArray) (more : ByteArray := .empty) : Except String Dictionary := do
  let encoding ← Grammar.encodingOf affixes
  let grammar := Grammar.read encoding affixes
  let words := encoding.decode (Grammar.withoutMark words)
  let reading := (Grammar.lines words).foldl addLine ({ grammar }, {}) (start := 1)
  let (dictionary, _) := (Grammar.lines more).foldl addLine reading
  return dictionary.withReplacements grammar.replacements.toList

end Dictionary

end Spell
