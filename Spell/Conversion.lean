import Std.Data.HashMap

/-!
# Conversions

Before a word is looked up, some of its characters are replaced, such as a curly apostrophe or a ligature. Other tables do the
same with suggestions before a person sees them.
-/

namespace Spell

structure ConversionRule where
  pattern : List Char
  /-- Whether the pattern only counts at the start of a word. -/
  isAtStart : Bool := false
  /-- Whether the pattern only counts at the end of a word. -/
  isAtEnd : Bool := false
  replacement : String

/-- The rules by the first character of their patterns, those with the longest patterns first. -/
abbrev Conversion := Std.HashMap Char (Array ConversionRule)

namespace Conversion

/-- Adds what a line of an affix file says. An underscore stands for the start or the end of a word. A rule takes the place of
an earlier one with the same pattern. -/
def add (conversion : Conversion) (pattern replacement : String) : Conversion :=
  let characters := pattern.toList
  let isAtStart := characters.head? == some '_'
  let characters := if isAtStart then characters.tail else characters
  let isAtEnd := characters.getLast? == some '_'
  let characters := if isAtEnd then characters.dropLast else characters
  let rule : ConversionRule := { pattern := characters, isAtStart, isAtEnd, replacement }
  match characters with
  | [] => conversion
  | first :: _ => conversion.alter first fun rules? =>
    let others := (rules?.getD #[]).filter fun other =>
      !(other.pattern == characters && other.isAtStart == isAtStart && other.isAtEnd == isAtEnd)
    let place := (others.findIdx? fun other => other.pattern.length < characters.length).getD others.size
    some (others.insertIdx! place rule)

/-- Goes through a word from left to right and replaces what the rules say. -/
def apply (conversion : Conversion) (word : String) : String :=
  if conversion.isEmpty then word else go word.length "" word.toList true
where
  go : Nat → String → List Char → Bool → String
    | 0, result, _, _ | _, result, [], _ => result
    | fuel + 1, result, c :: rest, isStart =>
      let rule? := (conversion.getD c #[]).find? fun rule =>
        rule.pattern.isPrefixOf (c :: rest) && (!rule.isAtStart || isStart)
          && (!rule.isAtEnd || rule.pattern.length == rest.length + 1)
      match rule? with
      | some rule => go fuel (result ++ rule.replacement) ((c :: rest).drop rule.pattern.length) false
      | none => go fuel (result.push c) rest false

end Conversion

end Spell
