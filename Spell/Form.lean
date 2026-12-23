import Spell.Dictionary

/-!
# Forms of words

A word can be in the list, or come from one there with affixes: a prefix, a suffix, or one of each, and one more of one kind.
-/

namespace Spell

/-- What the list says about a word. -/
structure Entry where
  word : String
  flags : FlagSet
  /-- Whether the word has capitals after its first letter in the list, but was looked up without them. -/
  isHidden : Bool := false

/-- A word of the list with the affixes that it has. -/
structure Form where
  entry : Entry
  /-- The outer affix of the kind that can come twice. These are suffixes, unless the grammar has complex prefixes. -/
  outer? : Option Affix := none
  /-- The affix of the same kind between it and the word. -/
  inner? : Option Affix := none
  /-- The affix of the other kind. -/
  other? : Option Affix := none

namespace Dictionary

/-- The entries of the list for a word. -/
def entries (dictionary : Dictionary) (word : String) : List Entry :=
  match dictionary.words[word]? with
  | some entries => entries.map ({ word, flags := · })
  | none => (dictionary.capitalized[word]?.map ({ word, flags := ·, isHidden := true })).toList

/-- Finds the first form of a word with affixes that fulfills a condition. With `isSimple`, it has one affix on each side at most. -/
def findForm? (dictionary : Dictionary) (word : String) (accepts : Form → Bool) (isSimple := false) : Option Form :=
  let grammar := dictionary.grammar
  let isWhole (stem : String) (group : AffixGroup) : Bool :=
    !grammar.isFullStrip && stem.utf8ByteSize == group.strip.utf8ByteSize
  let find? (isPrefix : Bool) (word : String) (find? : String → AffixGroup → Option Form) : Option Form :=
    (if isPrefix then grammar.prefixes else grammar.suffixes).find? isPrefix word fun stem group =>
      if isWhole stem group then none else find? stem group
  /- What the conditions of affixes are about. -/
  let letters (isPrefix : Bool) (stem : String) : List Char :=
    if isPrefix then stem.toList else stem.toList.reverse
  /- An affix on a word, or on one that has an affix on the other side. -/
  let withOne (isPrefix : Bool) (word : String) (other? : Option Affix) : Option Form :=
    find? isPrefix word fun stem group =>
      match dictionary.entries stem with
      | [] => none
      | found =>
        let letters := letters isPrefix stem
        group.affixes.findSome? fun affix =>
        if !affix.condition.holds letters then none else
        found.findSome? fun entry =>
          let flags := entry.flags
          let isAllowed := match other? with
            | none => flags.contains affix.flag
            | some other => affix.crosses && (flags.contains affix.flag || other.flags.contains affix.flag)
              && (flags.contains other.flag || affix.flags.contains other.flag)
          let form := { entry, outer? := some affix, other? }
          if isAllowed && accepts form then some form else none
  /- The same for two affixes. If the outer one allows that on the other side, this does not matter any more for the rest. -/
  let withTwo (isPrefix : Bool) (word : String) (other? : Option Affix) : Option Form :=
    find? isPrefix word fun middle outer =>
      if !outer.canBeOuter then none else
      find? isPrefix middle fun stem group =>
        if !group.allowsOuter then none else
        match dictionary.entries stem with
        | [] => none
        | found =>
          let (letters, outerLetters) := (letters isPrefix stem, letters isPrefix middle)
          group.affixes.findSome? fun inner =>
          if !inner.condition.holds letters then none else
          outer.affixes.findSome? fun last =>
            if !(inner.flags.contains last.flag && last.condition.holds outerLetters) then none else
            found.findSome? fun entry =>
              let flags := entry.flags
              let isAllowed := match other? with
                | none => flags.contains inner.flag
                | some other => last.crosses && if last.flags.contains other.flag then flags.contains inner.flag
                  else inner.crosses && (flags.contains inner.flag || other.flags.contains inner.flag)
                    && (flags.contains other.flag || inner.flags.contains other.flag)
              let form := { entry, outer? := some last, inner? := some inner, other? }
              if isAllowed && accepts form then some form else none
  let isTwice := grammar.hasComplexPrefixes
  let withOther := find? (!isTwice) word fun stem group =>
    let letters := letters (!isTwice) stem
    group.affixes.findSome? fun other =>
      if !other.condition.holds letters then none else
      ((dictionary.entries stem).findSome? fun entry =>
        let form := { entry, other? := some other }
        if entry.flags.contains other.flag && accepts form then some form else none)
      <|> (if other.crosses then withOne isTwice stem (some other) else none)
  withOther <|> withOne isTwice word none <|> if isSimple then none else
    withTwo isTwice word none <|> find? (!isTwice) word fun stem group =>
      let letters := letters (!isTwice) stem
      group.affixes.findSome? fun other =>
        if other.crosses && other.condition.holds letters then withTwo isTwice stem (some other) else none

/-- Whether a word with affixes is right by itself. -/
def isFinished (grammar : Grammar) (form : Form) : Bool :=
  let needs (affix : Affix) : Bool := affix.flags.has grammar.needAffix?
  let isPart (affix : Affix) : Bool := affix.flags.has grammar.onlyInCompound?
  let isHalf (affix : Affix) : Bool := affix.flags.has grammar.circumfix?
  (form.outer?.isNone || !form.entry.flags.has grammar.onlyInCompound?) &&
  match form.outer?, form.inner?, form.other? with
  | none, _, none => false
  | none, _, some other => !needs other && !isPart other
  | some outer, none, none => !needs outer && !isPart outer && !isHalf outer
  | some outer, none, some other =>
    !(needs outer && needs other) && !isPart outer && !isPart other && isHalf outer == isHalf other
  | some _, some inner, none => !isPart inner && !isHalf inner
  | some outer, some inner, some other =>
    !isPart inner && (if outer.flags.contains other.flag then !isHalf inner else isHalf inner == isHalf other)

end Dictionary

end Spell
