import Spell.Form
import Spell.Mistake

/-!
# Compounds
-/

namespace Spell

/-- Where a word stands in a compound. -/
inductive Place where
  | first | middle | last
deriving BEq, Hashable

/-- A word in a compound. -/
structure Part where
  text : String
  form : Form

/-- Whether a part is so short that it may only be there because of a mistake. -/
def Part.isShort (part : Part) : Bool :=
  part.text.length <= 3

/-- What a compound has so far. -/
structure Tally where
  /-- The number of parts, if it is not more than two. -/
  parts : Nat := 0
  /-- The number of words. Some parts count twice. -/
  words : Nat := 0
  syllables : Nat := 0
  /-- Whether one of the parts is short. -/
  hasShort : Bool := false
deriving BEq, Hashable

namespace Tally

/-- The syllables of a part that count. Those of an ending do not, such as `-ban` in `élelmiszeriparban`: it is a suffix that cannot
have another one. Neither does the `-i` of an adjective. -/
private def syllablesIn (grammar : Grammar) (part : Part) : Nat :=
  let syllables (text : String) : Nat := (text.toList.filter grammar.vowels.contains).length
  let isAdjective (text : String) : Bool := text.endsWith "i" && !text.endsWith "yi" && !text.endsWith "ti"
  syllables part.text - part.form.outer?.elim 0 fun suffix =>
    if suffix.flags.flags.isEmpty then syllables suffix.text else if isAdjective suffix.text then 1 else 0

/-- Counts one more part of a compound. What does not matter stays at zero, so that fewer tallies are different. -/
def add (tally : Tally) (grammar : Grammar) (part : Part) : Tally where
  parts := min 2 (tally.parts + 1)
  hasShort := tally.hasShort || part.isShort
  words := if grammar.compoundWordMax?.isNone then 0 else
    tally.words + if part.form.entry.flags.has grammar.compoundRoot? then 2 else 1
  syllables := if grammar.isHungarian then tally.syllables + syllablesIn grammar part else 0

/-- Whether a compound does not have too many words. Hungarian allows more if they have few syllables. -/
def isAllowed (tally : Tally) (grammar : Grammar) : Bool :=
  grammar.compoundWordMax?.all fun most => tally.words <= most
    || grammar.maxSyllables > 0 && tally.syllables <= grammar.maxSyllables

end Tally

/-- What is known about a word that is taken apart. The same parts come up again and again. -/
private structure Memory where
  forms : Std.HashMap (Place × String) (Option Part) := {}
  listed : Std.HashMap String Bool := {}
  ways : Std.HashMap (Option Char × String × Tally) (Option (List Part)) := {}

namespace Dictionary

/-- The flag that a word can have for a place in a compound. -/
private def flagOf? (grammar : Grammar) : Place → Option Flag
  | .first => grammar.compoundBegin?
  | .middle => grammar.compoundMiddle?
  | .last => grammar.compoundEnd?

/-- Whether something has a flag that allows it to be at a place in a compound. -/
private def fits (grammar : Grammar) (place : Place) (flags : FlagSet) : Bool :=
  flags.has grammar.compoundFlag? || flags.has (flagOf? grammar place)

private def entryFits (grammar : Grammar) (place : Place) (entry : Entry) : Bool :=
  !entry.isHidden && !entry.flags.has grammar.needAffix? && fits grammar place entry.flags

/-- Whether a word with affixes can be at a place in a compound because it has `flag?`. -/
private def formFits (grammar : Grammar) (place : Place) (flag? : Option Flag) (form : Form) : Bool :=
  let isPermitted (affix : Affix) : Bool := affix.flags.has grammar.compoundPermit?
  let needs (affix : Affix) : Bool := affix.flags.has grammar.needAffix?
  let isPart (affix : Affix) : Bool := affix.flags.has grammar.onlyInCompound?
  let isHalf (affix : Affix) : Bool := affix.flags.has grammar.circumfix?
  let root := form.entry.flags
  !form.entry.isHidden &&
  let fits (affix : Affix) : Bool := root.has flag? || affix.flags.has flag?
  match form.outer?, form.inner?, form.other? with
  | none, _, none => false
  | none, _, some other => fits other && (place != .last || isPermitted other) && !needs other
  | some outer, none, none =>
    fits outer && (if place == .last then !isPart outer || outer.text.isEmpty else isPermitted outer)
      && !needs outer && !isHalf outer
      && !(place != .last && flag? == grammar.compoundFlag? && outer.flags.has grammar.compoundEnd?)
  | some outer, none, some other =>
    fits outer && isPermitted (if place == .last then other else outer) && !(needs outer && needs other)
      && isHalf outer == isHalf other
  | some outer, some inner, other? =>
    (place == .last || grammar.hasMoreCompoundSuffixes) && fits inner
      && !root.has grammar.onlyInCompound? && !isPart inner
      && (match other? with
        | some other => if outer.flags.contains other.flag then !isHalf inner else isHalf inner == isHalf other
        | none => !isHalf inner)

/-- Finds how a word can be a part of a compound with its affixes. -/
private def withAffixes? (dictionary : Dictionary) (place : Place) (word : String) : Option Part := do
  let grammar := dictionary.grammar
  let endsHere (affix : Affix) : Bool := affix.flags.has grammar.compoundForbid?
  let find? (flag? : Option Flag) : Option Form :=
    if flag?.isNone then none else
    dictionary.findForm? word (formFits grammar place flag?) (isSimple := place != .last && !grammar.hasMoreCompoundSuffixes)
  let form ← find? grammar.compoundFlag? <|> find? (flagOf? grammar place)
  guard !(form.other?.any endsHere || form.inner?.any endsHere
    || ((place != .last || form.other?.isSome && form.inner?.isNone) && form.outer?.any endsHere))
  return { text := word, form }

/-- Finds how a word can be at a place in a compound. -/
private def partAt? (dictionary : Dictionary) (place : Place) (word : String) : Option Part := do
  let grammar := dictionary.grammar
  let entries := dictionary.entries word
  guard !(place != .last && entries.head?.any (·.flags.has grammar.compoundForbid?))
  let part ← ((entries.find? (entryFits grammar place)).map fun entry => { text := word, form := { entry } })
    <|> dictionary.withAffixes? place word
  guard !(part.form.entry.flags.has grammar.forbiddenWord?)
  return part

/-- Up to which places a word can be the beginning of a compound, and from which on it can be the end of one. -/
def seams (dictionary : Dictionary) (word : Letters) : Array Nat × Array Nat :=
  let isPart (place : Place) (start stop : Nat) : Bool :=
    (dictionary.partAt? place (.ofList (word.extract start stop).toList)).isSome
  let size := word.size
  let beginnings := (Array.range' 1 (size - 1)).foldl (init := #[0]) fun beginnings stop =>
    if beginnings.any fun start => isPart (if start == 0 then .first else .middle) start stop then beginnings.push stop
    else beginnings
  let ends := (Array.range' 1 (size - 1)).foldr (init := #[size]) fun start ends =>
    if ends.any fun stop => isPart (if stop == size then .last else .middle) start stop then ends.push start else ends
  (beginnings, ends)

/-- Whether some letters of a word can be a part of a compound. -/
def canBePart (dictionary : Dictionary) (letters : Letters) (isFirst isLast : Bool) : Bool :=
  (dictionary.partAt? (if isFirst then .first else if isLast then .last else .middle) (.ofList letters.toList)).isSome

/-- The ends of the characters of a word from some place on. -/
partial def endings (word : String) (from' : Nat) (position : String.Pos.Raw := ⟨from'⟩) : List Nat :=
  if position.byteIdx >= word.utf8ByteSize then [] else
  let next := position.next word
  next.byteIdx :: endings word from' next

/-- Whether a word is right without being a compound, and nothing speaks against suggesting it. -/
def isSimple (dictionary : Dictionary) (word : String) : Bool :=
  let grammar := dictionary.grammar
  let isFine (entry : Entry) : Bool := !entry.isHidden && !entry.flags.has grammar.onlyInCompound?
    && !entry.flags.has grammar.forbiddenWord? && !entry.flags.has grammar.noSuggest? && !entry.flags.has grammar.substandard?
  match dictionary.entries word with
  | [] => (dictionary.findForm? word (isFinished grammar)).any (isFine ·.entry)
  | entries => entries.any (fun entry => isFine entry && !entry.flags.has grammar.needAffix?)
    || (dictionary.findForm? word fun form => form.other?.isNone && isFinished grammar form).any (isFine ·.entry)

/-- Whether two words can stand next to each other. `before?` is the letter before both, and `rest` what comes after the first
one. If it is simplified, its first letter is not written. -/
private def isBoundary (grammar : Grammar) (before? : Option Char) (part : Part) (rest : String) (next : Part)
    (isSimplified : Bool) : Bool :=
  let left := part.text.toList.reverse ++ before?.toList
  let isCapital (c : Char) : Bool := grammar.alphabet.lower c != c
  let hasCapital := match left, rest.toList with
    | a :: _, b :: _ => a != '-' && b != '-' && (isCapital a || isCapital b)
    | _, _ => false
  let isTriple := match left, if isSimplified then rest.toList.tail else rest.toList with
    | a :: left, b :: rest => a == b && (left.head? == some a || rest.head? == some a)
    | _, _ => false
  let isForbidden (pattern : BoundaryPattern) : Bool :=
    let (first, second) := (part.form.entry, next.form.entry)
    part.text.endsWith pattern.before && rest.startsWith pattern.after && (!pattern.isBare || part.text.endsWith first.word)
      && pattern.beforeFlag?.all first.flags.contains && pattern.afterFlag?.all second.flags.contains
  !(grammar.checksCase && hasCapital) && !(grammar.checksTriple && isTriple) && !grammar.boundaryPatterns.any isForbidden

/-- Whether a compound is rather another word with a small mistake at one of the short parts. -/
private def isMistake (dictionary : Dictionary) (word : String) (parts : List Part) : Bool :=
  let letters := word.toList.toArray
  let (found, _) := parts.foldl (init := (false, 0)) fun (found, start) part =>
    let stop := start + part.text.length
    (found || part.isShort && (Mistake.around dictionary.grammar letters (start - 1) (stop + 1)).any fun word =>
      dictionary.isSimple (.ofList word.toList), stop)
  found

/-- Whether the list says that a word is wrong, or this follows from a suffix. -/
def isForbidden (dictionary : Dictionary) (word : String) : Bool :=
  let entry? := (dictionary.entries word).head? <|> (dictionary.findForm? word fun form => form.other?.isNone).map (·.entry)
  entry?.any (·.flags.has dictionary.grammar.forbiddenWord?)

/-- Whether the list has a compound as two words with a space between them. If the grammar asks for it, this also looks for a word
that people could write with these letters by mistake. -/
private def isListed (dictionary : Dictionary) (compound : String) : Bool :=
  let isKnown (word : String) : Bool :=
    !(dictionary.entries word).isEmpty || (dictionary.findForm? word (isFinished dictionary.grammar)).isSome
  let ends := endings compound 0
  ends.length > 2 && ends.dropLast.any (fun k => dictionary.isSimple
      (String.Pos.Raw.extract compound 0 ⟨k⟩ ++ " " ++ String.Pos.Raw.extract compound ⟨k⟩ compound.rawEndPos))
    || dictionary.grammar.checksReplacements &&
      (Mistake.replacements dictionary compound.toList.toArray false).any (isKnown <| .ofList ·.toList)

/-- Finds how a word can come first in what Hungarian writes together before a hyphen, though the words are apart otherwise:
`köztársasági elnök` becomes `köztársaságielnök-választás`. The letters are those of the flags in its dictionary. -/
private def beforeHyphen? (dictionary : Dictionary) (word : String) : Option Part :=
  let grammar := dictionary.grammar
  let isMovable (flags : FlagSet) : Bool := ['F', 'G', 'H'].any fun flag => flags.contains flag.val
  let bare? := ((dictionary.entries word).find? (isMovable ·.flags)).map ({ entry := · })
  let form? (_ : Unit) := dictionary.findForm? word fun form => isFinished grammar form && form.outer?.any fun suffix =>
    suffix.flags.has grammar.compoundEnd? || suffix.flags.has grammar.compoundForbid?
  (bare?.or (form? ())).map ({ text := word, form := · })

/-- What to look for when a word is taken apart. -/
private structure Search where
  /-- Whether the word does not start with a capital. -/
  isSmall : Bool
  /-- Whether a short part can have more than one other beside it. -/
  allowsShort : Bool := false
  /-- Whether the word comes before a hyphen in Hungarian. -/
  isBeforeHyphen : Bool := false

/-- Takes a word apart, the way that is found first. -/
private partial def partsWith? (dictionary : Dictionary) (word : String) (search : Search) : Option (List Part) :=
  (go none word {}).run' {}
where
  form? (place : Place) (text : String) : StateM Memory (Option Part) := do
    if let some known := (← get).forms[(place, text)]? then return known
    let found := dictionary.withAffixes? place text
    modify fun memory => { memory with forms := memory.forms.insert (place, text) found }
    return found
  isListed (text : String) : StateM Memory Bool := do
    if let some known := (← get).listed[text]? then return known
    let found := dictionary.isListed text
    modify fun memory => { memory with listed := memory.listed.insert text found }
    return found
  /- Takes the rest of the word apart. -/
  go (before? : Option Char) (rest : String) (tally : Tally) : StateM Memory (Option (List Part)) := do
    if let some known := (← get).ways[(before?, rest, tally)]? then return known
    let grammar := dictionary.grammar
    let ends := endings rest 0
    let length := ends.length
    let found ← (ends.zipIdx 1).findSomeM? fun (stop, size) => do
      if size < grammar.compoundMin || length - size < grammar.compoundMin then return none
      let text := String.Pos.Raw.extract rest 0 ⟨stop⟩
      let some part ← firstPart? (if tally.parts == 0 then .first else .middle) text | return none
      let rest := String.Pos.Raw.extract rest ⟨stop⟩ rest.rawEndPos
      let tally := tally.add grammar part
      if let some parts ← goOn before? part rest tally false then return some parts
      match text.toList.reverse with
      | a :: b :: _ :: _ =>
        if grammar.simplifiesTriple && a == b then goOn before? part (a.toString ++ rest) tally true else return none
      | _ => return none
    modify fun memory => { memory with ways := memory.ways.insert (before?, rest, tally) found }
    return found
  firstPart? (place : Place) (text : String) : StateM Memory (Option Part) := do
    if search.isBeforeHyphen && place == .first then return dictionary.beforeHyphen? text
    let grammar := dictionary.grammar
    let isForbidden (part : Part) : Bool := part.form.entry.flags.has grammar.forbiddenWord?
    let entries := dictionary.entries text
    if entries.head?.any (·.flags.has grammar.compoundForbid?) then return none
    let part? ← match entries.find? (entryFits grammar place) with
      | some entry => pure (some { text, form := { entry } })
      | none => form? place text
    return part?.filter (!isForbidden ·)
  goOn (before? : Option Char) (part : Part) (rest : String) (tally : Tally) (isSimplified : Bool) :
      StateM Memory (Option (List Part)) := do
    let grammar := dictionary.grammar
    let fits (next : Part) : Bool := isBoundary grammar before? part rest next isSimplified
    let isLast (last : Part) : StateM Memory Bool := do
      let flags := last.form.entry.flags
      let tally' := tally.add grammar last
      return fits last && !flags.has grammar.forbiddenWord? && !(grammar.checksDup && part.text == rest)
        && !(search.isSmall && flags.has grammar.forceUpperCase?) && (search.isBeforeHyphen || tally'.isAllowed grammar)
        && (search.allowsShort || tally.parts == 1 || !tally'.hasShort) && !(← isListed (part.text ++ rest))
    if let some entry := (dictionary.entries rest).find? (entryFits grammar .last) then
      let last := { text := rest, form := { entry } }
      if ← isLast last then return some [part, last]
    if let some last ← form? .last rest then
      if ← isLast last then return some [part, last]
    if tally.hasShort && !search.allowsShort then return none
    let some others ← go part.text.toList.getLast? rest tally | return none
    let some next := others.head? | return none
    if !fits next then return none
    let bare := next.form.entry.word
    if rest.startsWith bare && (← isListed (part.text ++ bare)) || (← isListed (part.text ++ rest)) then return none
    if grammar.forbiddenWord?.isSome && dictionary.isForbidden (part.text ++ rest) then return none
    return some (part :: others)

/-- Takes a word apart. `isSmall` says that it does not start with a capital.

Someone who mistypes a word often makes a compound of it that has a short part, such as `art|os|kopi` from `artroskopi`. So if there
is no way without one, and the parts are three or more, no word may be like it. -/
def parts? (dictionary : Dictionary) (word : String) (isSmall : Bool) : Option (List Part) :=
  let isHungarian := dictionary.grammar.isHungarian
  match if isHungarian then word.dropSuffix? "-" else none with
  | some word => dictionary.partsWith? word.copy { isSmall, isBeforeHyphen := true, allowsShort := true }
  | none => dictionary.partsWith? word { isSmall }
    <|> (dictionary.partsWith? word { isSmall, allowsShort := true }).filter (!dictionary.isMistake word ·)

/-- Whether a grammar has compounds. -/
def hasCompounds (grammar : Grammar) : Bool :=
  grammar.compoundFlag?.isSome || grammar.compoundBegin?.isSome

end Dictionary

end Spell
