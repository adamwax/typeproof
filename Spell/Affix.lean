import Spell.Flag
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Affixes

A rule of an affix file takes something from the start or the end of a word and adds something else there. To find out how a
word comes about, the rules are applied the other way round.
-/

namespace Spell

/-! ## Conditions -/

/-- What a condition says about one character. -/
inductive CharacterTest where
  | any
  | among (characters : List Char)
  | notAmong (characters : List Char)

def CharacterTest.holds (c : Char) : CharacterTest → Bool
  | any => true
  | among characters => characters.contains c
  | notAmong characters => !characters.contains c

/-- What the characters of a word have to be, from its start or its end, before it can have an affix. -/
abbrev Condition := List CharacterTest

namespace Condition

def holds : Condition → List Char → Bool
  | [], _ => true
  | _, [] => false
  | test :: condition, c :: word => test.holds c && holds condition word

/-- Reads a condition from left to right. A dot by itself asks for nothing, not even for a character. Nothing fulfills a
condition with a bracket that is never closed. -/
def read? (text : List Char) : Option Condition :=
  if text == ['.'] then some [] else go text.length text
where
  go : Nat → List Char → Option Condition
    | 0, _ | _, [] => some []
    | fuel + 1, '.' :: rest => (.any :: ·) <$> go fuel rest
    | fuel + 1, '[' :: rest => do
      let characters := rest.takeWhile (· != ']')
      let ']' :: rest := rest.drop characters.length | none
      let test := match characters with
        | '^' :: others => .notAmong others
        | _ => .among characters
      (test :: ·) <$> go fuel rest
    | fuel + 1, c :: rest => (.among [c] :: ·) <$> go fuel rest

end Condition

/-! ## Affixes -/

/-- A rule for a prefix or a suffix. -/
structure Affix where
  /-- The class that it belongs to. -/
  flag : Flag
  /-- Whether a word can have an affix on the other side, too. -/
  crosses : Bool
  /-- What a word loses where the affix comes. -/
  strip : String
  text : String
  /-- What a word with the affix can have. -/
  flags : FlagSet
  condition : Condition
deriving Inhabited

/-- Affixes with the same text that take the same from a word. -/
structure AffixGroup where
  strip : String
  affixes : Array Affix
  /-- Whether one of them can have another affix of its side outside of it. -/
  allowsOuter : Bool := false
  /-- Whether one of them can be outside of another affix of its side. -/
  canBeOuter : Bool := false
deriving Inhabited

/-- The affixes of one side. The bytes of their texts, from the outside of a word to the inside, lead from node to node. -/
structure AffixTable where
  children : Std.HashMap Nat Nat := {}
  nodes : Array (Array AffixGroup) := #[#[]]
deriving Inhabited

namespace AffixTable

@[inline] private def key (node : Nat) (byte : UInt8) : Nat := node * 256 + byte.toNat

def isEmpty (table : AffixTable) : Bool :=
  table.children.isEmpty && table.nodes.all (·.isEmpty)

/-- Adds an affix at the end of a path. -/
def insert (table : AffixTable) (path : List UInt8) (affix : Affix) : AffixTable :=
  let (table, node) := path.foldl (init := (table, 0)) fun (table, node) byte =>
    match table.children[key node byte]? with
    | some child => (table, child)
    | none =>
      let child := table.nodes.size
      ({ children := table.children.insert (key node byte) child, nodes := table.nodes.push #[] }, child)
  { table with nodes := table.nodes.modify node fun groups =>
      match groups.findIdx? (·.strip == affix.strip) with
      | some k => groups.modify k fun group => { group with affixes := #[affix] ++ group.affixes }
      | none => #[{ strip := affix.strip, affixes := #[affix] }] ++ groups }

def all (table : AffixTable) : Array Affix :=
  table.nodes.flatMap fun groups => groups.flatMap (·.affixes)

/-- Notes which affixes can stand next to each other. This is for the end, when all of them are there. -/
def withNeighbors (table : AffixTable) : AffixTable :=
  let all := table.all
  let classes : Std.HashSet Flag := .ofArray (all.map (·.flag))
  let allowed : Std.HashSet Flag := .ofArray (all.flatMap (·.flags.flags))
  { table with nodes := table.nodes.map fun groups => groups.map fun group => { group with
      allowsOuter := group.affixes.any (·.flags.flags.any classes.contains)
      canBeOuter := group.affixes.any (allowed.contains ·.flag) } }

/-- Finds something for a group of affixes that a word has at its start or its end, the short ones first. `find?` gets the word
without the affix. -/
@[specialize] def find? {α : Type} (table : AffixTable) (isPrefix : Bool) (word : String)
    (find? : String → AffixGroup → Option α) : Option α :=
  go 0 0 (word.utf8ByteSize + 1)
where
  go (node length fuel : Nat) : Option α :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let here := (table.nodes.getD node #[]).findSome? fun group =>
        let stem :=
          if isPrefix then group.strip ++ String.Pos.Raw.extract word ⟨length⟩ word.rawEndPos
          else String.Pos.Raw.extract word 0 ⟨word.utf8ByteSize - length⟩ ++ group.strip
        find? stem group
      if here.isSome then here
      else
        let position : String.Pos.Raw := ⟨if isPrefix then length else word.utf8ByteSize - length - 1⟩
        if h : position < word.rawEndPos then
          if length < word.utf8ByteSize then
            match table.children[key node (word.getUTF8Byte position h)]? with
            | some child => go child (length + 1) fuel
            | none => none
          else none
        else none

end AffixTable

end Spell
