import Spell.Compound

/-!
# Compounds by rules

A rule such as `AB*C` says that a compound can be a word with the flag `A`, any number of words with `B`, and one with `C`.
Dictionaries use this for numbers: `n*1t` with the digits and `1th` makes `11th` a word.
-/

namespace Spell

/-- What a compound still needs. -/
abbrev CompoundRule := List (Flag × Repetition)

namespace CompoundRule

/-- What is left to come after a word with these flags, in each way to read the rule. -/
def after (flags : FlagSet) : CompoundRule → List CompoundRule
  | [] => []
  | (flag, .once) :: rest => if flags.contains flag then [rest] else []
  | (flag, .maybe) :: rest => (if flags.contains flag then [rest] else []) ++ after flags rest
  | rule@((flag, .anyNumber) :: rest) => (if flags.contains flag then [rule] else []) ++ after flags rest

/-- Whether a compound can end here. -/
def isDone (rule : CompoundRule) : Bool :=
  rule.all (·.2 != .once)

end CompoundRule

namespace Dictionary

/-- Finds a way to make a word by one of the rules, from some place on, and returns what the list says about its parts. -/
partial def byRule? (dictionary : Dictionary) (word : String) (start : Nat) (rules : List CompoundRule) :
    Option (List Entry) :=
  let grammar := dictionary.grammar
  let left (entry : Entry) : List CompoundRule := rules.flatMap (CompoundRule.after entry.flags)
  let isLast (entry : Entry) : Bool := (left entry).any CompoundRule.isDone
  let find? (part : String) (accepts : Entry → Bool) : Option Entry :=
    (dictionary.entries part).find? fun entry => !entry.flags.has grammar.needAffix? && accepts entry
  let canEnd (form : Form) : Bool := (form.other?.isNone || form.inner?.isSome) && form.outer?.all fun affix =>
    !affix.flags.has grammar.needAffix? && !affix.flags.has grammar.onlyInCompound?
  let rest := String.Pos.Raw.extract word ⟨start⟩ word.rawEndPos
  let last? : Option (List Entry) := do
    guard (start > 0 && rest.length >= grammar.compoundMin)
    let entry ← find? rest isLast <|> ((dictionary.findForm? rest canEnd).map (·.entry)).filter isLast
    return [entry]
  (((endings word start).dropLast).zipIdx 1).findSome? (fun (stop, size) => do
    guard (size >= grammar.compoundMin)
    let entry ← find? (String.Pos.Raw.extract word ⟨start⟩ ⟨stop⟩) fun entry => !(left entry).isEmpty
    guard !entry.flags.has grammar.forbiddenWord?
    let others ← dictionary.byRule? word stop (left entry)
    guard !(others.length >= 2 && grammar.forbiddenWord?.isSome && dictionary.isForbidden rest)
    return entry :: others) <|> last?

end Dictionary

end Spell
